# Solution Review — Conjecture 00000001131 (PR 1290)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125062737`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001131; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `no_rule_from_invariants : ¬ ∃ rule : Invariants → Nat → Int, (∀ i, rule (invariants firstDegrees) i = chiYCoefficient firstDegrees i) ∧ (∀ i, rule (invariants secondDegrees) i = chiYCoefficient secondDegrees i)` (`lean/WeylSign.lean:63`). - **filed:** “The Hirzebruch χ_y-genus of the cohomology ring of the flag manifold G/B is an explicit polynomial in the sign distribution of the Weyl group.” - **issue:** None under the literal “sign distribution = counts of signs” reading. The Weyl groups of `A₁×B₃×G₂×G₂` and `A₂×A₂×B₄` both have rank 8, dimension 22, order 13824, and 6912 elements of each sign, but the coefficient of `y²` in `χ_y = P_W(−y)` is 32 vs 33 (the `t²` coefficients of the degree products are 32 vs 33). The Lean computes the two length polynomials by coefficient convolution, checks the invariants, and proves no function of those invariants can match both `χ_y` values. The report proves `χ_y = P_W(−y)` from the Bruhat cell decomposition.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1290. The submission gives a complete, formalised disproof of conjecture 00000001131.
