# Solution Review — Conjecture 00000008555 (PR 1251)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125005153`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008555; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "A finite lattice can be completely represented by binary relations; the minimal number of relations of a representation is at most |L|, with equality for geometric lattices."

**Decisive results.** `Conjecture00000008555.conjecture_00000008555_resolution` (Main.lean:2154): `(∀ (α) (L : BoundedLattice α), CompleteEqFamilyRep L 1) ∧ (∀ ... HasTwoValuedMeetRep L n) ∧ (IsGeometricLattice C1Lattice ∧ CompleteEqFamilyRep C1Lattice 0) ∧ (IsGeometricLattice B1Lattice ∧ ... HasOrderDimRep B1Lattice 1) ∧ ...`. for the equality clause. `CompleteEqFamilyRep L 1` is a complete lattice embedding of any bounded lattice into an equivalence-relation lattice via a single map (`completeEqFamilyRep_one`, Main.lean:946; `whitman_complete_representation`, Main.lean:893, proved from scratch). A single equivalence relation is a binary relation, so the minimal number is ≤ 1, hence strictly less than `|L|` for every geometric lattice with `|L| > 1`. The Lean also proves concrete strict inequalities for `B1` (order dimension 1 < 2), `B2` (2 < 4), `M3` (2 < 5), and proves `M3` has no Boolean `(∩,∪)` binary-relation family representation (`m3_no_boolRel_family_rep`, Main.lean:2127). The "equality for geometric lattices" reading as "min = |L|" is the natural reading of a tight upper bound; the submission also covers the image-cardinality reading where equality holds for all finite lattices, refuting the geometric characterization.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1251. The submission gives a complete, formalised disproof of conjecture 00000008555.
