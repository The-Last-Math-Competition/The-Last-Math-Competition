# Solution Review — Conjecture 00000003947 (PR 1253)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125005459`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000003947; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "The randomized and deterministic query complexities of undirected min-cut differ by at most a logarithmic factor, and both are of order Theta(m)."

**Decisive results.** `C3947.quadratic_lower_bound (ht : 0 < t) (tree : DecisionTree t) (correct : CorrectOnPromisedInputs ht tree) : ∃ across i, t * t ≤ (transcript (input ht across i) tree).length` (MinCutQueries.lean:414); `quadratic_exceeds_any_linear_bound (C : Nat) : ∃ t, 0 < t ∧ C * (8*t+2) < t*t` (MinCutQueries.lean:436). for the deterministic clause. The graph family `G0 + one candidate edge` has `m=8t+2` edges; type-1 candidates give a unit cut, type-2 candidates give minimum cut 2. Any decision tree making `< t^2` queries misses an unqueried candidate of each type, and both augmented graphs answer the same transcript, so a correct tree cannot have depth `< t^2` on all promised inputs. This is `Ω(t^2) = Ω(m^2)`, contradicting `Θ(m)`. The Lean formalizes the decision tree, transcript, truncation, and one-candidate-per-query counting; `CorrectOnPromisedInputs` is the algorithm-correctness hypothesis, not the conjecture. No vacuity: the base and promised graphs are explicit and checked symmetric/loopless.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1253. The submission gives a complete, formalised disproof of conjecture 00000003947.
