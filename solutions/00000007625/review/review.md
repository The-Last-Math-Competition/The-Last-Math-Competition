# Solution Review — Conjecture 00000007625 (PR 1302)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125131829`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007625; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `conjecture_00000007625_resolution : (∀ m, ExactCard (IsMinimalTwoSidedIdeal (F3PowRing (m+1))) (m+1) ∧ ... ) ∧ Nonempty (RingIso Cl10F3Ring (F3PowRing 2)) ∧ Nonempty (RingIso Cl11F3Ring Mat2F3Ring) ∧ ExactCard (IsMinimalTwoSidedIdeal Mat2F3Ring) 1 ∧ ExactCard (IsCentralPrimitiveIdempotent Mat2F3Ring) 1 ∧ (∀ r e, IsPrimOrthDecomp ... → r = 2) ∧ ExactCard (IsMinimalLeftIdeal Mat2F3Ring) 4 ∧ ExactCard (IsUnordPrimOrthDecomp Mat2F3Ring) 6 ∧ ExactCard (IsPrimOrthDecomp Mat2F3Ring 2) 12 ∧ ExactCard (IsIdempotent Mat2F3Ring) 14 ∧ ...` (`lean/Conjecture00000007625.lean:39`). - **filed:** “The count law of idempotent decompositions is the minimal-ideal count; the realization of minimality is the matrix factor; and the minimal realization of matrix factors is the center decomposition.” - **issue:** None. In `Cl₁,₁(F₃) ≅ M₂(F₃)`, the minimal two-sided ideal count is 1, the primitive orthogonal decomposition length is 2, the minimal left ideal count is 4, the unordered primitive decomposition count is 6, the ordered count is 12, and the total idempotent count is 14. These are pairwise different, so the “count law = minimal-ideal count” fails under either the length reading or the number-of-decompositions reading; the division-algebra and local-algebra examples also refute the matrix-factor and center-decomposition clauses. The Lean proves the exact cardinalities and the ring isomorphisms unconditionally.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1302. The submission gives a complete, formalised disproof of conjecture 00000007625.
