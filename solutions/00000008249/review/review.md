# Solution Review — Conjecture 00000008249 (PR 1339)

**Submission:** feiyuceng06-prog — `feiyuceng06-prog_submission_20261126110623`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008249; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "… the axiomatic completeness of convex combinations of the two solutions (characterization of mixtures) is the pair scale-covariance plus Pareto (a two-axiom characterization law)."

**Decisive results.** `disprove_conjecture_00000008249` (Submission/Basic.lean:315): `¬ MixtureCharacterization`, where `MixtureCharacterization := ∀ f : Rule, (ScaleCovariant f ∧ ParetoRule f) ↔ FixedWeightMixtureRule f` | Scale covariance plus Pareto efficiency do not characterize Nash–Kalai–Smorodinsky mixtures: the lexicographic rule (maximize player 1, then player 2) is scale covariant and Pareto but is not a fixed-weight mixture on the explicit polygon. `counterexample_lex_not_mixture` proves the lex point \((32,44/3)\) is not on the segment between Nash \((27,18)\) and KS \((64/3,64/3)\); the lex rule is Pareto and scale covariant. This is exactly a counterexample to the claimed two-axiom characterization.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1339. The submission gives a complete, formalised disproof of conjecture 00000008249.
