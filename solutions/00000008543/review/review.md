# Solution Review — Conjecture 00000008543 (PR 1238)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001129`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008543; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The automorphism group of a Boolean lattice is the symmetric group; its irreducible automorphisms are of transposition type; and the isomorphism classification is uniquely determined by the dimension.”

**Decisive results.** `Conjecture00000008543.conjecture_00000008543_disproved` (line 2904): `¬ Conjecture00000008543_General`. Stronger `conjecture_00000008543_all_three_clauses_false` (line 2911) and finite `conjecture_00000008543_finite_disproved` (line 2966). 00000008543 `PR 1238 | | On B_3 the 3-cycle is irreducible under four natural notions but has order 3, not transposition type; infinite Boolean lattices also refute the other clauses.` - **issue**: none. For finite \(B_n\), \(\operatorname{Aut}(B_n)\cong S_n\), so clause I and the finite clause III hold. Clause II is refuted by the cyclic shift \(\sigma_3=(0\,1\,2)\in\operatorname{Aut}(B_3)\): - it fixes only \(\bot,\top\), so it is direct-factor irreducible; - it preserves no proper nontrivial Boolean sublattice; - it is not a product of disjoint-support automorphisms; - on the even-weight hyperplane \(W_0\subset B_3\) over \(\mathbb F_2\), it cycles the three nonzero vectors, so it is \(\mathbb F_2\)-linearly irreducible. Yet \(\sigma_3^2\ne\mathrm{id}\), so it is not an involution and not of transposition type under any of the three transposition notions. The Lean proves all four irreducibility predicates for `cycleAut 2` and the failure of atom-transposition, conjugate-transposition, and involution. It also proves that no atom transposition is direct-factor irreducible. For infinite Boolean lattices, the report constructs \(L_*=\Ldyad\times B_2\) whose automorphism group has a nontrivial centre and is not any symmetric group, and \(L_{\mathrm{fc}}\) vs \(L_{\mathrm{fc}}\times L_{\mathrm{fc}}\) which are non-isomorphic but share atom-set cardinality, \(\mathbb F_2\)-dimension, chain height, and cardinality. The Lean formalizes these. The term “irreducible automorphism” is not completely standard, but the submission tests four natural notions and the 3-cycle satisfies all of them; the counterexample is robust. No vacuity.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1238. The submission gives a complete, formalised disproof of conjecture 00000008543.
