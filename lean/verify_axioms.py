#!/usr/bin/env python3
"""
Fail-Closed Lean 4 Axiom Allowlist Verifier for Translative3DV1 (v1.0.0).

Executes `lake env lean check_axioms.lean` (or validates captured output in --test mode)
and FAILS CLOSED unless:
  1. Every `#print axioms <decl>` declaration in `check_axioms.lean` (118 theorems) is accounted for.
  2. Every non-empty output line strictly matches Lean's `#print axioms` format (no warnings/errors/extra output).
  3. The union of all reported axioms is a subset of {"propext", "Classical.choice", "Quot.sound"}.
     Any occurrence of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom aborts immediately.
"""
import os
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O / -OO")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRINT_DECL_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$")
DEPENDS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def parse_expected_decls(lean_file: str):
    decls = []
    with open(lean_file, encoding="utf-8") as fp:
        for raw in fp:
            m = PRINT_DECL_RE.match(raw.strip())
            if m:
                decls.append(m.group(1))
    if not decls:
        raise ValueError(f"No #print axioms directives found in {lean_file}")
    if len(set(decls)) != len(decls):
        raise ValueError(f"Duplicate #print axioms directives in {lean_file}")
    return decls


def validate_axiom_output(stdout_text: str, stderr_text: str, expected_decls: list):
    if stderr_text.strip():
        raise ValueError(f"Unexpected stderr from check_axioms.lean:\n{stderr_text.strip()}")
    seen = {}
    union_axioms = set()
    for raw in stdout_text.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        m_dep = DEPENDS_RE.fullmatch(ln)
        m_none = NONE_RE.fullmatch(ln)
        if m_dep:
            decl = m_dep.group(1)
            raw_list = m_dep.group(2).strip()
            axioms = [a.strip() for a in raw_list.split(",") if a.strip()] if raw_list else []
            disallowed = sorted(set(axioms) - ALLOWED_AXIOMS)
            if disallowed:
                raise ValueError(f"Disallowed axiom(s) {disallowed} in '{decl}'")
            if decl in seen:
                raise ValueError(f"Duplicate output line for '{decl}'")
            seen[decl] = axioms
            union_axioms.update(axioms)
        elif m_none:
            decl = m_none.group(1)
            if decl in seen:
                raise ValueError(f"Duplicate output line for '{decl}'")
            seen[decl] = []
        else:
            raise ValueError(f"Unexpected/unparsed output line from Lean: {ln!r}")

    expected_set = set(expected_decls)
    missing = sorted(expected_set - set(seen.keys()))
    extra = sorted(set(seen.keys()) - expected_set)
    if missing or extra:
        raise ValueError(f"Declaration coverage mismatch: missing={missing[:5]} ({len(missing)}), extra={extra[:5]} ({len(extra)})")
    if not union_axioms.issubset(ALLOWED_AXIOMS):
        raise ValueError(f"Axiom union contains disallowed axioms: {sorted(union_axioms - ALLOWED_AXIOMS)}")
    return len(seen), sorted(union_axioms)


def run_self_tests():
    decls = ["Foo.a", "Foo.b"]
    n, u = validate_axiom_output(
        "'Foo.a' depends on axioms: [propext, Quot.sound]\n'Foo.b' does not depend on any axioms\n",
        "",
        decls,
    )
    if n != 2 or u != ["Quot.sound", "propext"]:
        raise RuntimeError(f"Self-test positive case failed: n={n}, u={u}")

    bad_cases = [
        ("sorryAx", "'Foo.a' depends on axioms: [propext, sorryAx]\n'Foo.b' does not depend on any axioms\n", ""),
        ("ofReduceBool", "'Foo.a' depends on axioms: [propext, Lean.ofReduceBool]\n'Foo.b' does not depend on any axioms\n", ""),
        ("trustCompiler", "'Foo.a' depends on axioms: [Lean.trustCompiler]\n'Foo.b' does not depend on any axioms\n", ""),
        ("custom axiom", "'Foo.a' depends on axioms: [MyCustomAxiom]\n'Foo.b' does not depend on any axioms\n", ""),
        ("missing decl", "'Foo.a' depends on axioms: [propext]\n", ""),
        ("stderr warning", "'Foo.a' depends on axioms: [propext]\n'Foo.b' does not depend on any axioms\n", "warning: something"),
    ]
    for label, out_s, err_s in bad_cases:
        try:
            validate_axiom_output(out_s, err_s, decls)
        except ValueError:
            continue
        raise RuntimeError(f"Self-test negative case erroneously passed: {label}")
    print(f"[AXIOM ALLOWLIST SELF-TEST PASS] {len(bad_cases)}/{len(bad_cases)} disallowed/malformed cases rejected!")


def main():
    if sys.argv[1:] == ["--test"]:
        run_self_tests()
        return
    lean_dir = os.path.dirname(os.path.abspath(__file__))
    check_file = os.path.join(lean_dir, "check_axioms.lean")
    expected_decls = parse_expected_decls(check_file)
    res = subprocess.run(
        ["lake", "env", "lean", "check_axioms.lean"],
        cwd=lean_dir,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        raise SystemExit(f"AXIOM CHECK FAIL: lake env lean check_axioms.lean exited {res.returncode}")
    n_checked, union_axioms = validate_axiom_output(res.stdout, res.stderr, expected_decls)
    sys.stdout.write(res.stdout)
    print(
        f"[LEAN AXIOM ALLOWLIST PASS] {n_checked}/{len(expected_decls)} declarations verified; "
        f"axiom union = {union_axioms} <= {sorted(ALLOWED_AXIOMS)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
