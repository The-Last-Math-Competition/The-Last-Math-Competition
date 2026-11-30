# Solution Review — Conjecture 00000001242 (PR 1236)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124202900`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001242; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The graphs with min-lit number at most ⌈n/2⌉ are exactly those with an odd bipartition.”

**Decisive results.** `Conjecture00000001242.conjecture_00000001242_false_all_conventions` (line 1490): `(rule : MoveRule) (mlMode : MinLitMode) (bipMode : OddBipMode) : ¬ Conjecture00000001242 rule mlMode bipMode`. 00000001242 `PR 1236 | | K3 is non-bipartite yet reaches ≤ ceil(3/2) lit vertices from every initial configuration under all 24 conventions.` - **issue**: none. The Lean formalizes all \(2\times3\times4=24\) combinations of: - move rule \(\sigma^-\) (open neighbourhood) or \(\sigma^+\) (closed neighbourhood); - min-lit starting from all-lit, worst-case over all initial configurations, or worst-case over nonempty initial configurations; - four odd-bipartition predicates (exists some odd part, exists both odd, every some odd, every both odd). For \(K_3\), the graph is connected and non-bipartite, so no odd-bipartition predicate holds. From any initial configuration, if the lit count is already \(\le2\), zero moves suffice; otherwise pressing any lit vertex \(v\) gives, under \(\sigma^-\), \(\{v\}\cup([3]\setminus S_0)\) of size \(4-|S_0|\le2\), and under \(\sigma^+\), the complement of size \(3-|S_0|<2\). The Lean proves this for all \(n\ge3\) (`completeGraph_reach_le_ceilHalf`) and specializes to \(K_3\). The master theorem refutes the conjecture for every convention. The report additionally covers connected bipartite graphs and trees. No vacuity (K2 is a positive witness; K3 is a genuine counterexample).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1236. The submission gives a complete, formalised disproof of conjecture 00000001242.
