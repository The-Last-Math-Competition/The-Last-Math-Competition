# Solution Review — Conjecture 00000004768 (PR 1243)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001134`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004768; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “Its linear extension count is an explicit hook-length type product, the denominator is the product of block sizes, and the count is computable in polynomial time.”

**Decisive results.** `Conjecture4768.disproof_conjecture4768_standard` (line 2822): `(PolyTimeComputable : (Nat → Nat) → Prop) : ¬ Conjecture4768_Standard PolyTimeComputable`. Supporting `nc4_no_integer_hook_formula` (line 2783), `nc4_linExt` (line 2678). 00000004768 `PR 1243 | | Block-size formula fails at n=3; e(NC_4) has prime factor 53 > 14, excluding every integer hook-length formula.` - **issue**: none. The submission computes \(e(\mathrm{NC}_3)=6\) and \(D_3=24\), so \(|\mathrm{NC}_3|!/D_3=5\ne6\); the literal block-size formula already fails at \(n=3\). At \(n=4\), it proves \(e(\mathrm{NC}_4)=1{,}399{,}200=2^5\cdot3\cdot5^2\cdot11\cdot53\) by two independent methods: a hand bipartite-telescoping count over the 720 orderings of the six coatoms, and an order-ideal DP over the 234 lower sets of \(\mathrm{NC}_4\). Since \(53>14=|\mathrm{NC}_4|\), \(e(\mathrm{NC}_4)\nmid14!\); hence there is no integer hook-length formula \(|\mathrm{NC}_4|!=e(\mathrm{NC}_4)\prod_{\pi}h(\pi)\) with positive integer \(h\). It also rules out bounded-factor rational products and proves the analogous failure for the full partition lattice \(\Pi_n\). The Lean formalizes the lattices, the DP engine and its soundness, the exact counts, the prime 53, Euclid’s lemma, and the non-divisibility results. The disproof of the product-formula clause is unconditional; the polynomial-time clause is not needed once the product formula is false. No vacuity (positive witnesses at \(n=1,2\)).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1243. The submission gives a complete, formalised disproof of conjecture 00000004768.
