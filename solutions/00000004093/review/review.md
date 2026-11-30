# Solution Review — Conjecture 00000004093 (PR 1234)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124203147`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004093; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “For graphs the colored and uncolored Euler characteristics are converted through the chromatic polynomial, with values an explicit combination of the chromatic polynomial evaluated at −n and at −1.”

**Decisive results.** `C4093.no_chromatic_rule` (line 167): `(rule : List Edge → Int) (respects : ∀ a b, SameChromaticData a b → rule a = rule b) : (¬ ∀ g, rule g = eulerCharacteristic (orderedCells g)) ∧ (¬ ∀ g, rule g = eulerCharacteristic (unorderedCells g))`. Supporting `counterexample` (line 159) and `same_chromatic_data` (line 96). 00000004093 `PR 1234 | | P4 and K_{1,3} have the same chromatic polynomial but different two-particle configuration Euler characteristics.` - **issue**: none. \(P_4\) (edges \(01,12,23\)) and \(K_{1,3}\) (edges \(01,12,13\)) are both trees on four vertices, so both have chromatic polynomial \(t(t-1)^3\). The Lean proves a bijection between the proper colorings of the two graphs for every finite palette (the `changeLast` transposition), which is stronger than equality of chromatic polynomials. It then enumerates the products of cells with disjoint closures: - \(F_2(P_4)\): 12 zero-cells, 12 one-cells, 2 two-cells, \(\chi=2\); - \(F_2(K_{1,3})\): 12, 12, 0, \(\chi=0\); - unordered quotients: 6,6,1, \(\chi=1\) and 6,6,0, \(\chi=0\). The report justifies the identification of these cell counts with the topological configuration-space Euler characteristics via the Prue–Scrimshaw stable-equivalence theorem and a direct deformation-retraction argument (moving pairs on an edge to its endpoints, incident-edge pairs toward far endpoints, disjoint edges fixed). The theorem then rules out any rule that respects the chromatic data. The only caveat is that the Lean formalizes the cell-count Euler characteristic, not the topological retraction; but the report supplies the retraction in detail, and the combinatorial core is exact. The counterexample is faithful and non-vacuous.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1234. The submission gives a complete, formalised disproof of conjecture 00000004093.
