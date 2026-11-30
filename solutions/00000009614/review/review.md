# Solution Review — Conjecture 00000009614 (PR 1296)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125131827`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000009614; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `no_stationary_surjection : ¬ ∃ f : StationaryLimit stepA → StationaryLimit stepB, ∀ target, ∃ source, f source = target` (`lean/Conjecture9614.lean:236`). - **filed:** “The dimension groups of two mixing SFTs are order-isomorphic if and only if the Perron eigenvalues λ_A and λ_B generate the same real algebraic number field with agreeing unit group cosets.” - **issue:** None. `A = J₂` and `B = J₃ − I₃` are symmetric zero-one matrices; `A` is positive and `B² = J₃ + I₃` is positive, so both shifts are mixing. Both have Perron eigenvalue 2 (row sum 2), hence the same field `Q` and the same unit coset (ratio 1). The dimension group of `A` is `Z[1/2]` (rank 1); that of `B` is `Z[1/2]³` (rank 3), so they are not isomorphic as groups or ordered groups. The Lean forms the stationary limits over `F₃`, proves they have 3 and 27 elements, and proves no surjection; the report identifies `G_T/3G_T` with these limits, which is a standard direct-limit argument.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1296. The submission gives a complete, formalised disproof of conjecture 00000009614.
