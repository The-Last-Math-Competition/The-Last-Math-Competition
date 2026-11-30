# Solution Review — Conjecture 00000007173 (PR 1247)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125003546`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007173; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The endpoints of the majorization chain are the ordered spectra, and the realization of the endpoints is permutation similarity."

**Decisive results.** `Conjecture00000007173.conjecture_00000007173_false_all_readings` (Main.lean:1023): a conjunction beginning `(StrictMajorizes [2,0] [1,1] ∧ IsSymm 2 A_plus ∧ HasOrderedSpectrum2 A_plus 2 0 ∧ diagVec2 A_plus = [1,1] ∧ ¬ PermSimilar 2 A_plus (diagMat2 2 0) ∧ ¬ PermSimilar 2 A_plus A_minus) ∧ ...`. for the permutation-similarity clause. `A_plus = [[1,1],[1,1]]` and `A_minus = [[1,-1],[-1,1]]` both have ordered spectrum `(2,0)` and diagonal `(1,1)` (`refutation_schur_horn_lower_endpoint`, Main.lean:743), yet neither is permutation-similar to `diag(2,0)`, and they are not permutation-similar to each other. This is an unconditional refutation of the natural reading "matrices realizing the same spectral endpoint are permutation-similar." The Schur–Horn lower endpoint `(1,1)` is also not an ordered rearrangement of `(2,0)`, refuting the endpoint-identity clause under the same reading. The capstone is a bundle rather than a single `¬ Conjecture` definition, but each conjunct is proved unconditionally and the report's Table 6 maps the decisive theorem to it.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1247. The submission gives a complete, formalised disproof of conjecture 00000007173.
