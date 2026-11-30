# Solution Review — Conjecture 00000001821 (PR 1257)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125010022`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001821; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "N₅ = 317,206,375 and N₆ = 242,467,530,000 (a priori predictions of the mirror map); the numerics agree digit-by-digit with the known B-model coefficients."

**Decisive results.** `QuinticMirror.statedDegreeFiveFails : coefficient (instantonNumbers 6) 5 ≠ 317206375` and `statedDegreeSixFails : coefficient (instantonNumbers 6) 6 ≠ 242467530000` (QuinticMirror.lean:105, 109), with `computedThroughDegreeSix : instantonNumbers 6 = #[0, 2875, 609250, 317206375, 242467530000, 229305888887625, 248249742118022000]` (QuinticMirror.lean:98). The filed values are the standard degree-3 and degree-4 instanton numbers; the degree-5 and degree-6 values are `229,305,888,887,625` and `248,249,742,118,022,000`. The Lean computes the mirror periods, Yukawa coefficients, and Lambert-series instanton numbers by exact rational arithmetic and proves the two inequalities. The report's table matches. No hypotheses, no `native_decide` (uses `decide` on exact `Rat` arrays). The only interpretive point is the standard definition of `N_d` as degree-`d` instanton number, which the conjecture's definition gives.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1257. The submission gives a complete, formalised disproof of conjecture 00000001821.
