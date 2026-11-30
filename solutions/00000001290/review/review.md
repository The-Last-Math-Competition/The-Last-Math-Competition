# Solution Review — Conjecture 00000001290 (PR 1262)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125011403`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001290; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The generating function of Sprague–Grundy values is rational if and only if the game is short and local (a rationality criterion)."

**Decisive results.** `Conjecture00000001290.conjecture_00000001290_false` (Main.lean:187): `¬ Conjecture_BoundedStep_OGF ∧ ¬ Conjecture_BoundedOutDegree_OGF ∧ ¬ Conjecture_FiniteSubtraction_OGF ∧ ¬ Conjecture_BoundedStep_OGF_Q ∧ ¬ Conjecture_BoundedStep_Fibers ∧ ¬ Conjecture_BoundedOutDegree_Fibers ∧ ¬ Conjecture_FiniteSubtraction_Fibers ∧ ¬ Conjecture_BoundedStep_PPositions ∧ ¬ Conjecture_FiniteSubtraction_PPositions`. The Lean proves the necessity direction fails with single-pile Nim (`nimGame`: `G(n)=n`, rational OGF `x/(1-x)^2`, not bounded-step/outdegree local) and the odd-subtraction game; and the sufficiency direction fails with the short, step-1, outdegree-1 `lacunaryLocalGame` whose SG values are `1` exactly at `2^k` (`k≥2`) and `0` elsewhere. `lacunarySeq_not_rational_ogf` (Counterexamples.lean:475) proves `∑ x^{2^k}` is not rational over `Q(x)` from first principles. The game is short (`lacunaryLocalGame_isShort`, line 432), bounded-step local (line 426), and bounded-outdegree local (line 411), so this is a direct counterexample to "short and local ⇒ rational." No vacuity; the SG sequence is checked recursively.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1262. The submission gives a complete, formalised disproof of conjecture 00000001290.
