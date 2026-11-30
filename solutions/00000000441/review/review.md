# Solution Review — Conjecture 00000000441 (PR 1275)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125021524`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000441; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The transition matrix of the multisymmetric monomial basis is triangular with determinant a power of two; and the exponent is a function of the number of variable sets.”

**Decisive results.** `Conjecture00000000441.lean:116` `theorem conjecture_00000000441_disproved : ¬SatisfiesTriangularPowerOfTwo M_e_22 ∧ ¬SatisfiesTriangularPowerOfTwo M_h_22 ∧ ¬SatisfiesTriangularPowerOfTwo M_p_31 ∧ ¬SatisfiesTriangularPowerOfTwo M_e_111 ∧ ¬SatisfiesTriangularPowerOfTwo M_e_1111 ∧ ¬SatisfiesTriangularPowerOfTwo M_h_1111` The report explicitly notes that the filed sentence does not specify the partner basis, and tests the three standard multiplicative bases `{e_Λ}`, `{h_Λ}`, `{p_Λ}` (plus the augmented monomial basis). The exact matrices are proved to be genuine basis transition matrices by `IsBasisTransition`; `M(e,m)_{(2,2)}` and `M(h,m)_{(2,2)}` have determinant 3, `M(e,m)_{(1,1,1,1)}` has −96, and `M(p,m)_{(3,1)}` has 12, none a power of two. At fixed r = 2, the p-basis determinants 1, 2, 32 vary with multidegree, refuting “exponent is a function of the number of variable sets.” The capstone is unconditional and matches the report.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1275. The submission gives a complete, formalised disproof of conjecture 00000000441.
