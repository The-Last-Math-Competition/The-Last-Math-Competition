# Solution Review — Conjecture 00000007615 (PR 1261)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125011354`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007615; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The double-star sign is a power of minus one with exponent a dimension combination; the combination exponent is the product of codimensions; and the sign law gives the self-duality condition in middle dimension with condition codimension one."

**Decisive results.** `HodgeDoubleStar.not_Conjecture7615_LiteralRiemannian : ¬ Conjecture7615_LiteralRiemannian` (ConjectureAnalysis.lean:638), `not_Conjecture7615_CharitableRiemannian` (ConjectureAnalysis.lean:652), `not_Conjecture7615_PseudoRiemannian` (ConjectureAnalysis.lean:669). `Conjecture7615_LiteralRiemannian` requires `hodgeStar (hodgeStar ω) = signPow ((n-p)*(n-p)) * ω` and a nonzero self-dual 1-form in `R^2`. for the literal/charitable readings. The Lean constructs the exterior algebra and Hodge star from first principles (`hodgeStar_hodgeStar_sigOfRS` proves `** = (-1)^{p(n-p)+s}`), and `refute_codimProduct_riem3_deg0` (ConjectureAnalysis.lean:584) shows the literal `(n-p)^2` exponent fails on `0`-forms in `R^3`; `refute_riemannian_codim1_selfDual` (ConjectureAnalysis.lean:598) shows no nonzero self-dual 1-form in `R^2`; `riemannian_selfDual_codim_ne_one` (ConjectureAnalysis.lean:609) shows every positive-definite self-dual middle form has codimension ≠ 1; and the Lorentzian `R^{5,1}` example has a nonzero self-dual 3-form at codimension 3. The conjecture is false under the literal and the charitable readings; the only true reading (dual-pair exponent `p(n-p)` in Riemannian signature) is not sufficient to save clause C3.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1261. The submission gives a complete, formalised disproof of conjecture 00000007615.
