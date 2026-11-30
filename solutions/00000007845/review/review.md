# Solution Review — Conjecture 00000007845 (PR 1335)

**Submission:** feiyuceng06-prog — `feiyuceng06-prog_submission_20261126101525`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007845; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "The worst value of \(R(A)\) over full-row-rank \(A\) is \(1-\kappa^{-2}\) (\(\kappa\) the condition number), and the bound is exact."

**Decisive results.** `conjecture_00000007845_false` (Submission/Basic.lean:87): `(RemainingClaims : Prop) : ¬ (ClaimedBound Real.sqrt ∧ RemainingClaims) ∧ ¬ (ClaimedBound id ∧ RemainingClaims)` | For \(A=I_2\), \(\kappa=1\), the randomized Kaczmarz one-step expected squared relative error is \(1/2>0=1-\kappa^{-2}\), a direct counterexample to the exact worst-case rate. `ClaimedBound` is the natural universal upper-bound reading; the identity \(2\times2\) matrix has \(\kappa=1\), and with error \((1,0)\) the two rows give errors \(0\) and \((1,0)\), hence \(R=1/2\). The `RemainingClaims` argument is a universally quantified placeholder only because the first conjunct is already false; no extra assumption is used.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1335. The submission gives a complete, formalised disproof of conjecture 00000007845.
