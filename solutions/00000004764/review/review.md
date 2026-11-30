# Solution Review — Conjecture 00000004764 (PR 1263)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125011816`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004764; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The conversion of Boolean to free convolution is an explicit power of two, the exponent is controlled by the partition structure of the moment order, and it is exact at the generating function level."

**Decisive results.** `BooleanFreeConv.conjecture_00000004764_false` (MainTheorems.lean:551): a conjunction of generating-function foundations and refutations, including `¬ IsRatPowTwoRatio (krewerasDen 3 2) (krewerasNum 3)`, `¬ IsRatPowTwoRatio (krewerasDen 6 2) (krewerasNum 6)`, `¬ IsRatPowTwoRatio (bernoulliMoments 6) (bercoviciPataBF bernoulliMoments 6)`, `¬ IsSignedPowTwoRatio (wignerFreeCumulants 4) (boolFromMoments wignerMoments 4)`, `¬ IsRatPowTwoRatio (boolConv bernoulliMoments bernoulliMoments 4) (freeConv ... 4)`, and `¬ IsRatPowTwoRatio ((intPartitions 3).length) ((ncPartitions 3).length)`. The Lean proves the exact Kreweras ratio `N_NC(λ)/N_Int(λ) = (1/(n+1)) C(n+1, k)`, which takes the non-power-of-two values `3/2` at `n=3, λ=(2,1)`, `5/2` at `n=5, λ=(3,2)`, `3` at `n=6, λ=(4,2)`, and `5` at `n=6, λ=(2,2,2)`. It also proves the Bercovici–Pata map sends Bernoulli to Wigner and that the moment ratio at order 6 is `5`, not a rational power of two; the direct Boolean/free self-convolution ratio at order 4 is `6/4=3/2`; and the partition-lattice ratio at order 3 is `5/4`. These are direct refutations of the "explicit power of two" clause under all four standard readings. No vacuity: the series and partition lattices are explicitly defined and checked.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1263. The submission gives a complete, formalised disproof of conjecture 00000004764.
