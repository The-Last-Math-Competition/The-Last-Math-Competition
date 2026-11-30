# Solution Review — Conjecture 00000007626 (PR 1315)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125143854`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007626; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The connected-family spectrum of idempotents is finite; the bound of finiteness is the matrix-block count; and the bound of the matrix-block count is the isomorphism-class counting."

**Decisive results.** `Conjecture00000007626.double_reverse_inequality_master` (Main.lean:4170): `Nonempty (EquivBij (IdemSpectrum (PowRing 2 K)) (Fin 2 → Bool)) ∧ ExactAlgIsoClassCount (fun _ : Fin 2 => K) 1 ∧ Nonempty (EquivBij (IdemSpectrum (PowRing 2 (Mat2 K))) (Fin 2 → Fin 3)) ∧ ExactAlgIsoClassCount (fun _ : Fin 2 => Mat2 K) 1 ∧ ...`; the direct M₂ counterexample is `Mat2.mat2IdemSpectrumEquivFin3 : EquivBij (IdemSpectrum (Mat2 K)) (Fin 3)` (Main.lean:2737); also `all_idempotents_exceed_block_count` (Main.lean:4043) and `clause3_refuted_homogeneous` (Main.lean:4155). | M₂(K) has exactly three idempotent components but one Artin–Wedderburn matrix block, directly violating the filed bound; the Lean formalizes this and the general product inequality. `IdemSpectrum (Mat2 K) ≃ Fin 3` proves three connected components (0, I, and the rank-one idempotents) while `b(M₂(K)) = 1`; the general theorem `all_idempotents_exceed_block_count` proves `∏(n_i+1) > b`. This is a direct counterexample to the filed upper bound under the literal all-idempotents reading. The report also shows the proper/central cases and identifies primitive idempotents as the only salvage, but the filed text does not restrict to primitive idempotents. The Lean definitions (`PolyConn`, `IdemSpectrum`, `ProperIdemSpectrum`, `LeftIdealIso`) are genuine and non-vacuous (`QField` and `F2` witnesses).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1315. The submission gives a complete, formalised disproof of conjecture 00000007626.
