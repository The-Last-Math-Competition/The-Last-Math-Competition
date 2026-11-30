# Solution Review — Conjecture 00000001284 (PR 1252)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125005156`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001284; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The density of square values in the nim-square sequence is zero; the decay of the zero density is a logarithmic power with exponent negative one half."

**Decisive results.** `Conjecture00000001284.every_nat_is_nimSquare (n : Nat) : IsNimSquare n` (Main.lean:1354) and `interpretationA_nimSquare_density_one (N : Nat) : nimSquareCount N = N` (Main.lean:1366); also `interpretationB_refute_inv_sqrt_log_decay` (Main.lean:1859). The Lean constructs Conway's nim-multiplication via the quadratic field tower, proves the Frobenius square map is a bijection (`existsUnique_nimSq`, Main.lean:1034), so every natural number is a nim-square and the density is 1, not 0. Under the alternative reading (ordinary integer squares among `x⊗x`), the Lean proves the density is zero but decays as `Θ(N^{-1/2})`, refuting the `(log N)^{-1/2}` claim (`interpretationB_ratio_to_inv_sqrt_log_tends_to_zero`, Main.lean:1819; `interpretationB_refute_inv_sqrt_log_decay`, Main.lean:1859). Either reading makes the conjunction false. No vacuity: the nimber field is built from `Nat` with explicit operations and checked samples.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1252. The submission gives a complete, formalised disproof of conjecture 00000001284.
