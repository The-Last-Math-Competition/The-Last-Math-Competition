# Solution Review — Conjecture 00000008537 (PR 1226)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124171230`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008537; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “A finite modular lattice embeds into a subspace lattice with linear dimension at most |L|; and the minimal embeddings are of projective geometry type.”

**Decisive results.** `Conjecture8537.counterexample_no_subspace_embedding` (line 2185): `{K : Type u} [DivisionRing K] {V : Type v} [AddCommGroup V] [VectorSpace K V] : ¬ Nonempty (LatticeEmbedding CounterexampleLattice (Subspace K V))`. Supporting `embed_sub3_F2_forces_char2` (line 1706) and `embed_sub3_F3_forces_char3` (line 1836). 00000008537 `PR 1226 | | Explicit 43-element modular lattice with no lattice embedding into any subspace lattice over any division ring.` - **issue**: none. The construction is the ordinal gluing of the 16-element Fano subspace lattice \(\mathrm{Sub}_3(\mathbb F_2)\) beneath the 28-element \(\mathrm{Sub}_3(\mathbb F_3)\), sharing the top of the first with the bottom of the second, giving 43 elements. The Lean defines `CounterexampleLattice` as the subtype of the product satisfying the glue predicate, proves it is a modular lattice of cardinality 43, and proves it has no embedding into `Subspace K V` for any division ring \(K\) and any vector space \(V\). The key characteristic-forcing theorems are proved unconditionally: - any lattice embedding of \(\mathrm{Sub}_3(\mathbb F_2)\) forces \(1+1=0\); - any lattice embedding of \(\mathrm{Sub}_3(\mathbb F_3)\) forces \(1+1+1=0\). The proofs use the Fano collinearity and a frame/direct-sum argument modulo \(W_0=\varphi(\hat 0)\); the Lean formalizes the frame lemmas and the final contradiction. The gluing restricts to embeddings of both sub-lattices, forcing characteristics 2 and 3 simultaneously, impossible. The conclusion is stronger than the conjecture’s dimension bound (no embedding at all, any dimension). Non-vacuity is certified by `sub3F2_positive_witness` (the Fano lattice genuinely embeds into its own 3-dimensional subspace lattice). The report and Lean match.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1226. The submission gives a complete, formalised disproof of conjecture 00000008537.
