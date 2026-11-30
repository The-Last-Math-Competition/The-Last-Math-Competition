# Solution Review — Conjecture 00000007604 (PR 1280)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125023148`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007604; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The realization dimension equals the half-dimension power of two and the spectrum is complete; the carrier of the realization is the minimal ideal; and the carrier of the minimal ideal is the matrix realization of the simple module.”

**Decisive results.** `SpinorMinimalIdeals.lean:38` `theorem conjecture_00000007604_complete_resolution : (Cl11Alg.IsMinimalLeftIdeal Cl11.SpinorIdeal ∧ HasQDim Cl11Alg Cl11.SpinorIdeal (2^(2/2)) ∧ …) ∧ ((∀ m d, d*d ≠ 2^(2*m+1)) ∧ (∀ S, Cl10Alg.IsMinimalLeftIdeal S → HasQDim Cl10Alg S 1 ∧ ¬ HasQDim Cl10Alg S 2 ∧ …)) ∧ (∀ S, Cl02Alg.IsMinimalLeftIdeal S → HasQDim Cl02Alg S 4 ∧ ¬ HasQDim Cl02Alg S (2^(2/2))) ∧ …` The filed “half-dimension power of two” is `2^{n/2}`. For odd n this is irrational, and the Lean proves the arithmetic obstruction `d*d ≠ 2^{2m+1}`; in `Cl_{1,0}`, every minimal left ideal has dimension 1, not 2. For the even non-split `Cl_{0,2} ≅ H`, every minimal left ideal is the whole 4-dimensional division algebra, not 2. The degenerate `Λ(Q²)` has unique minimal left ideal of dimension 1. These are unconditional refutations of the unqualified dimension clause. The positive even split `Cl_{1,1}` case is proved with `HasQDim` defined by an explicit linear bijection, and the report’s charitable/literal distinction is explicit. The capstone matches the report.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1280. The submission gives a complete, formalised disproof of conjecture 00000007604.
