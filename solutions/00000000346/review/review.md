# Solution Review — Conjecture 00000000346 (PR 1230)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124200720`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000346; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “For the continued fraction of e, limsup q_{n+1}/q_n^{1+ε} = 0 for every ε > 0.”

**Decisive results.** `C346.eventual_rational_bounds` (line 104): `(r B : Nat) (hr : 0 < r) : ∃ N, ∀ n, N ≤ n → (B * denominator (n + 1)) ^ r < denominator n ^ (r + 1)`. 00000000346 `PR 1230 | | Lean proves the decisive eventual inequality; the report derives the stated limit for every ε > 0.` - **issue**: none. The Lean defines the partial quotients of Euler’s continued fraction by the block formula \((1,2(j+1),1)\), the denominator recurrence \(q_{n+1}=a_{n+1}q_n+q_{n-1}\), and proves: - \(q_{n+1}\le(n+2)q_n\); - \(2q_n\le q_{n+2}\); - \(2^s\le q_{2s}\). From these it proves the integer inequality \((Bq_{n+1})^r<q_n^{r+1}\) for all sufficiently large \(n\). The report then takes the positive \(r\)-th root and chooses \(r,B\) with \(1/r\le\varepsilon\), \(1/B<\delta\), obtaining \(q_{n+1}/q_n^{1+\varepsilon}<1/B<\delta\). This is a complete proof of the limit. The Lean’s theorem is the hard arithmetic core; the final epsilon step is elementary real analysis and is given in full in the report. No conditional hypotheses, no vacuity. The indexing \(q_0=1\) is explicitly fixed and matches the convergent denominators of \(e\).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1230. The submission gives a complete, formalised proof of conjecture 00000000346.
