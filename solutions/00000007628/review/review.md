# Solution Review — Conjecture 00000007628 (PR 1279)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125023144`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007628; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The conversion constant is the ideal dimension law and the minimal-ideal dimension is exactly the spinor dimension; the law is exact with test by semisimple decomposition; and the automorphism group of the ideal is the symplectic group.”

**Decisive results.** `Conjecture00000007628/Main.lean:61` `theorem conjecture_00000007628_complete_refutation {K F : Type} [CommField K] [CommField F] (hcharK : (1:K)+1 ≠ 0) (hcharF : (1:F)+1 ≠ 0) : (∀ X : Mat2 K, X ≠ 0 → ∃ L1 R1 L2 R2, … = I2) ∧ (∀ x : Ext2 K, x ≠ 0 → ∃ m, Ext2.mul m x = Ext2.e12) ∧ … ∧ (MulEquiv (ClModAut K) ClModAut.comp (Sp2 F) Sp2.mul → False) ∧ …` The natural reading of “automorphism group of the ideal” is the automorphism group of the left module/ideal. In `Cl_{1,1} ≅ M₂`, a minimal left ideal `S` is a simple module with `End_Cl(S) ≅ K`, so `Aut_Cl(S) ≅ K^×`, abelian, not `Sp₂(F)`; the Lean proves `MulEquiv (ClModAut K) … (Sp2 F) → False`. The dimension clause also fails for minimal two-sided ideals (M₂ itself, dimension 4 ≠ 2), for degenerate `Λ(K²)` (1 ≠ 2), and for division `Cl_{0,2} ≅ H` (4 ≠ 2). The report isolates a positive `Cl_{1,1}` case where a *pairing-isometry* group is `Sp₂`, but that is an extra structure not present in the filed “automorphism group of the ideal.” The capstone is unconditional and matches the report’s five-reading analysis.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1279. The submission gives a complete, formalised disproof of conjecture 00000007628.
