# gns-reflection-quotient-v2

Standalone zero-Mathlib Lean 4.36.0 formalization and zero-floating-point exact Python/SymPy verification suite for **ARR-2026-2TBRDN2DE598KSXD (v2)**:

> **The Quotient That Is Not the Identity: Arbitrary-Depth Degenerate Reflection Pairings, Transfer-Operator Null-Space Invariance, and Exact Isometric GNS Reconstruction for Finite-State Lattice Chains**  
> Lluis Eriksson — Independent Researcher, Östersund, Sweden (`editor@airr.science`)  
> Canonical AIRR.SCIENCE record: https://airr.science/papers/ARR-2026-2TBRDN2DE598KSXD/

## Verification Highlights

- **Lean 4.36.0 (Zero Mathlib):** 43 audited theorems across `lean/GNSQuotientCore.lean` (11 core theorems) and `lean/GNSQuotientModels.lean` (32 model & reconstruction theorems), built with `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
- **Zero-Float Exact Python/SymPy:** AST-audited exact `Fraction`/`sympy.Rational` verification across 6 quantitative suites (`src/exact_verify.py`), 7/7 `pytest -W error` tests passing (`tests/test_exact_verify.py`), producing `data/exact_tables.json`.
- **Reproducible Vector Figures & Manuscript:** `scripts/generate_figures.py` produces the two vector PDFs in `figures/`; `paper.tex` + `references.bib` compile to `paper.pdf`.

## Quick Start

```bash
# 1. Build Lean 4.36.0 proofs and audit axioms
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 2. Run AST zero-float audit, exact verification suites, and pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

## Companion AIRR.SCIENCE Papers

- Single-slice $\mathbb{Z}_2$ identity-quotient chain: https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/
- Spatial-slice bond/site reflection collapse: https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/
- Anisotropic Ising strip uniform Dobrushin transfer gap: https://airr.science/papers/ARR-2026-3NE8S0F70089P8PF/

## License

Code, Lean proofs, tests, and data are released under the **MIT License** (`LICENSE`). The manuscript is licensed under **CC-BY-4.0** (`LICENSES/MANUSCRIPT.md`) and metadata under **CC0-1.0**.
