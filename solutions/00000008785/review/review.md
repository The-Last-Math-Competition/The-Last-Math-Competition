# Solution Review — Conjecture 00000008785 (PR 1336)

**Submission:** feiyuceng06-prog — `feiyuceng06-prog_submission_20261126102115`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008785; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "… with single-step convergence rate exactly \(1-2/\sqrt{\kappa}\)."

**Decisive results.** `conjecture_00000008785_false` (Submission/Basic.lean:230): `∀ᵐ u ∂uniformStart, exampleMatrix *ᵥ u.val.ofLp ∉ krylov₁ … ∧ IsGreatest (ritzValues exampleMatrix (krylov₂ …)) … ∧ 0 < relativeError 2 (largestRitz … krylov₁ …) ∧ ¬ FactorBoundAtStart exampleMatrix 2 u.val.ofLp` | For \(A=\operatorname{diag}(1,3/2,2)\), \(\kappa=2\), the filed single-step rate \(1-2/\sqrt{\kappa}=1-\sqrt2<0\); the first Ritz error is positive while the next error is nonnegative, so the claimed contraction factor fails on a full-measure set of starts. The claim is literal (no restriction \(\kappa\ge 4\)); for \(\kappa=2\) the proposed factor is negative, and a nonnegative relative error cannot satisfy \(E_{k+1}\le qE_k\). The report also discusses the exact-ratio and asymptotic readings; the Lean `asymptoticFactor_ne` covers the nonnegativity argument.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1336. The submission gives a complete, formalised disproof of conjecture 00000008785.
