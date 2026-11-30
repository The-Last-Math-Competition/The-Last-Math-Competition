# Solution Review — Conjecture 00000001658 (PR 1288)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125061827`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001658; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `three_derived_label_types : (simpleCount 0 = 9 ∧ simpleCount 1 = 6 ∧ simpleCount 2 = 3) ∧ ∀ s t : Action, s ≠ t → ¬ Nonempty (LabelBijection (simpleCount s) (simpleCount t))` (`lean/CyclicActions.lean:165`). - **filed:** “The count of derived-equivalence classes of skew group algebras under cyclic group actions is at most 2.” - **issue:** None. Take `A = Q⁶` and `C₂ = {1,s}`; let `s` interchange the first `t` coordinate pairs and fix the rest, for `t = 1,2,3`. The skew group algebras `B_t = A ⋊ C₂` decompose as `(Q×Q)^{6−2t} × M₂(Q)^t`, with `12−3t = 9,6,3` simple modules. Semisimple finite-dimensional algebras are derived-equivalent only if they are Morita-equivalent, hence have the same number of simple modules; therefore the three are pairwise derived-inequivalent. The Lean proves the involutions, orbit decomposition, matrix-unit multiplication, exact counts, and the absence of a label bijection. The report supplies the standard derived-invariance argument.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1288. The submission gives a complete, formalised disproof of conjecture 00000001658.
