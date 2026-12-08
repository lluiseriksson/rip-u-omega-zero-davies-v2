"""AST Zero-Float Audit for ARR-2026-53WA9C4RB39JRRXF v2.

Verifies that every exact verification module under src/ and tests/ contains:
  - zero float literals (ast.Constant with isinstance(value, float))
  - zero calls to float() or complex()
  - zero imports of numpy/scipy/math floating-point evaluators in exact verification code
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_CALLS = {"float", "complex", "evalf"}
FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, complex):
            violations.append(f"{path}:{node.lineno}: complex float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden method .{node.func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import from {node.module}")
    return violations


def run_audit(repo_root: pathlib.Path | None = None) -> dict[str, object]:
    root = repo_root or pathlib.Path(__file__).resolve().parent.parent
    targets = sorted(
        list((root / "src").glob("*.py")) + list((root / "tests").glob("*.py"))
    )
    all_violations: list[str] = []
    for path in targets:
        all_violations.extend(audit_file(path))
    return {
        "files_audited": [str(p.relative_to(root)) for p in targets],
        "violation_count": len(all_violations),
        "violations": all_violations,
        "passed": len(all_violations) == 0,
    }


if __name__ == "__main__":
    result = run_audit()
    print(f"AST Zero-Float Audit: {len(result['files_audited'])} files checked, "
          f"{result['violation_count']} violations.")
    if not result["passed"]:
        for v in result["violations"]:
            print(f"  VIOLATION: {v}", file=sys.stderr)
        sys.exit(1)
    print("PASS: Strictly zero floats across src/ and tests/.")
