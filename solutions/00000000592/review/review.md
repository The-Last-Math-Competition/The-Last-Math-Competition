# Solution Review — Conjecture 00000000592 (PR 1248)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125004321`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000592; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The minimal number of generators of ω equals the type, and its set of degrees is exactly the pseudo-Frobenius numbers plus a constant."

**Decisive results.** `Conjecture00000000592.conjecture_592_false_numerical (K : Type) [CommField K] (c : Int) (G : List (HomogGen K S4679 c)) (hmin : IsMinimalHomogGenSet G) : G.length = 3 ∧ (∀ d, d ∈ G.map HomogGen.deg ↔ d = -5+c ∨ d = -3+c ∨ d = -2+c) ∧ (∀ constShift, ¬ (∀ d, d ∈ G.map HomogGen.deg ↔ ∃ f, IsPseudoFrobenius S4679 f ∧ d = f + constShift))` (Main.lean:878). For `S = <4,6,7,9>`, `PF(S) = {2,3,5}` is proved (`S4679_pf_two_three_five`, Main.lean:848) and the canonical-module generator degrees are `{-5+c, -3+c, -2+c}`; no integer `constShift` makes this set equal `{2+constShift, 3+constShift, 5+constShift}` (Main.lean:878–916). The generator-count half (3 = type) is also proved. The formalization models the graded canonical module as a graded vector space with support `c-d ∉ S` and proves the minimal-generator characterization abstractly (`minimal_gen_characterization`, Main.lean:621), with a non-vacuous field instance `Bool` and an explicit minimal generating set (`conjecture_592_counterexample_exists`, Main.lean:918). No hypotheses equivalent to the conclusion.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1248. The submission gives a complete, formalised disproof of conjecture 00000000592.
