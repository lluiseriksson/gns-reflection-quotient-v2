"""AST Zero-Float Audit for exact verification code (src/ and tests/)."""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    errors: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: forbidden literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top in FORBIDDEN_IMPORTS:
                errors.append(f"{path}:{node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                errors.append(f"{path}:{node.lineno}: forbidden float evaluation .{node.func.attr}()")
    return errors


def run_audit(repo_root: pathlib.Path | None = None) -> list[str]:
    base = repo_root or pathlib.Path(__file__).resolve().parent.parent
    targets = sorted((base / "src").glob("*.py")) + sorted((base / "tests").glob("*.py"))
    all_errors: list[str] = []
    for path in targets:
        all_errors.extend(audit_file(path))
    return all_errors


if __name__ == "__main__":
    errs = run_audit()
    if errs:
        for e in errs:
            print("AUDIT FAIL:", e, file=sys.stderr)
        raise SystemExit(1)
    print("AST ZERO-FLOAT AUDIT PASSED (0 float/complex literals or calls in src/ and tests/).")
