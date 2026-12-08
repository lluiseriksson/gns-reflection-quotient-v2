# Verification Report — ARR-2026-2TBRDN2DE598KSXD (v2)

## 1. Lean 4.36.0 Standalone Formalization (Zero Mathlib)

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build command:** `lake build` (`-DwarningAsError=true`)
- **Result:** PASS (10 jobs, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`)
- **Axiom audit command:** `lake env lean -DwarningAsError=true lean/AuditAxioms.lean`
- **Audited theorems:** 44 total (11 in `lean/GNSQuotientCore.lean`, 33 in `lean/GNSQuotientModels.lean`)
- **Axiom footprint:** strictly within `[propext, Classical.choice, Quot.sound]` (`timeShift_depthEmbed_comm` uses `[Quot.sound]` only, `axial_gauge_plaquette_eq_spin_bond` uses `[propext]` only, and 42 use `[propext, Classical.choice, Quot.sound]`)

## 2. AST Zero-Float Exact Python/SymPy Verification

- **AST audit:** `python src/ast_zero_float_audit.py` -> PASS (0 float/complex literals, imports, or conversions across `src/` and `tests/`)
- **Exact suites:** `python src/exact_verify.py` -> PASS (6/6 suites, exact output written to `data/exact_tables.json`)
- **Test runner:** `pytest -W error -v` -> PASS (7/7 tests)

## 3. Manuscript & Presentation Hygiene

- Compiled from `paper.tex` + `references.bib` with vector figures from `scripts/generate_figures.py`.
- Verified Page-1 vertical left-margin `AIRR.SCIENCE` branding stamp via `check_pdf_presentation.py` (0 errors).
- Verified Page-1 author identity (`Lluis Eriksson`, `Independent Researcher, Östersund, Sweden`, `editor@airr.science`).
- Verified zero legacy-archive strings across all repository files and `paper.pdf`.
