# Solution Review — Conjecture 00000008560 (PR 1239)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001130`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008560; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “Two finite lattice categories are equivalent iff the lattices are isomorphic; and the smallest nontrivial self-equivalence of the category is the duality equivalence, whose smallest example is the pentagon lattice at n = 3.”

**Decisive results.** `Conjecture00000008560.conjecture_00000008560_complete_resolution` (line 2066): `Clause1_PosetEquivIffIso ∧ Clause2a_DualityUniqueNontrivialAutoEquiv ∧ ¬ Conjecture00000008560_GlobalCardReading ∧ ¬ Conjecture00000008560_GlobalAnyParamReading ∧ ¬ Conjecture00000008560_PosetCovariantReading ∧ ¬ Conjecture00000008560_PosetContravariantReading`. 00000008560 `PR 1239 | | N5 is self-dual and has 5 elements, so it cannot be the smallest nontrivial example of order duality.` - **issue**: none. The submission proves the positive part: for thin poset categories, equivalence iff lattice isomorphism; and on the global category of finite lattices with order-preserving maps, every covariant self-equivalence is naturally isomorphic to the identity or to order duality. It then refutes the “pentagon at n=3” clause in every reading: - \(|L|=3\): the unique lattice is the 3-element chain \(C_3\), which is self-dual; there is no pentagon of cardinality 3. - \(N_5\) has cardinality 5, height 3, and 3 interior elements, but it is self-dual via \(\hat0\leftrightarrow\hat1\), \(a\leftrightarrow b\), \(c\) fixed; so order duality fixes it up to isomorphism and cannot be a nontrivial example. - The true minimal non-self-dual lattices are \(\mathbf1\oplus B_2\) and \(B_2\oplus\mathbf1\) at \(|L|=5\). - On individual thin categories, \(B_2\) (4 elements) already has a nontrivial covariant self-equivalence and \(C_2\) (2 elements) has a nontrivial contravariant self-duality; \(N_5\) is rigid. The Lean proves the positive theorems, the self-duality and rigidity of \(N_5\), the non-existence of a pentagon at cardinality 3, the minimal non-self-dual pair, and the four reading refutations. The filed clause is a conjunction, and the false “smallest example” subclause is directly refuted. No vacuity.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1239. The submission gives a complete, formalised disproof of conjecture 00000008560.
