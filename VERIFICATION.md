# Verification Report — ARR-2026-53WA9C4RB39JRRXF v2

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization
- **Source:** `lean/RIPUOmegaZero.lean`
- **Axiom Audit:** `lean/AuditAxioms.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Compiler Flags:** `-DwarningAsError=true`
- **Audited Theorems:** 38 substantive theorems over exact rationals `RatQ` and exact complex matrices `CMat d` ($M_d(\mathbb{Q}[i])$)
- **Axiom Discipline:** Strictly within `[propext, Classical.choice, Quot.sound]`; `0 sorry`, `0 warnings`, `0 native_decide`.

## 2. AST Zero-Float Exact Python/SymPy Suite
- **AST Zero-Float Audit:** `src/ast_zero_float_audit.py` — 3 files checked (`src/` and `tests/`), **0 float violations**.
- **Exact Symbolic/Rational Verifier:** `src/exact_verify.py` — **5/5 suites passed**, outputting `data/exact_verification_summary.json`.
- **Test Suite:** `pytest -W error -v` (`tests/test_rip_u_omega_zero.py`) — **6/6 tests passed**.

## 3. Manuscript & Presentation Gates
- **Manuscript:** `paper.tex` + `references.bib` + vector PDF figures (`figures/fig1_sech_and_boltzmann.pdf`, `figures/fig2_nonlinear_floor_and_directionality.pdf`) compiled cleanly with `pdflatex`/`bibtex` (0 warnings).
- **Presentation Gate:** Page-1 bold vertical left-margin `AIRR.SCIENCE` branding stamp passes `check_pdf_presentation.py` with 0 errors.
- **Canonical Citations:** All companion records cited via `https://airr.science/papers/<ARR_ID>/`.
