# Solution Review — Conjecture 00000004174 (PR 1233)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124202626`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004174; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “The equality configuration of the solution-count upper bound consists only of the main diagonal and its permutations, and any off-diagonal configuration lowers the count by at least one order.”

**Decisive results.** `Vinogradov.cubic_off_diagonal` (line 138): `(M : Nat) : ∃ f : Box M → OffDiagonal (12*M), injective f`. Supporting `family` (line 121), `reflection_equations` (line 83), `not_diagonal` (line 102). 00000004174 `PR 1233 | | An explicit cubic family of off-diagonal Vinogradov solutions has the same order as the diagonal count.` - **issue**: none. For \(a,b\in[M,2M-1]\), \(c\in[3M,4M-1]\), set \(x=(3a,3b,3c)\) and \(y=x-tw\) with \(t=a+b-2c\), \(w=(1,1,-2)\). Since \(w\) sums to zero and \(x\cdot w=3t\), \(w\cdot w=6\), the reflection preserves both the linear and quadratic power sums. All coordinates lie in \([1,12M]\); \(x\) has exactly one entry \(>6M\) while \(y\) has two, so \(y\) is not a permutation of \(x\). The map \((a,b,c)\mapsto(x,y)\) is injective because \(x\) recovers \(a,b,c\). Thus there are at least \(M^3\) off-diagonal solutions in the box, while the diagonal count is at most \(6(12M)^3\); the ratio is bounded below by a positive constant, so there is no order drop. The Lean proves the equations, bounds, non-diagonality, and injectivity, and constructs the injection into `OffDiagonal (12*M)`. The filed clause is about the equality configuration and the order drop; the family directly contradicts the order-drop claim. No conditional hypotheses, no vacuity.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1233. The submission gives a complete, formalised disproof of conjecture 00000004174.
