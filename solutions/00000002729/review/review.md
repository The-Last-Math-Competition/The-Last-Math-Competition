# Solution Review — Conjecture 00000002729 (PR 1224)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124150020`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000002729; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “The local criterion for CM-ness: a complex is CM if and only if all vertex links are CM plus connectivity; the iteration depth …”

**Decisive results.** `C2729.not_localCriterion` (line 197): `¬ (∀ facets : Facets, sortedFacets facets → fullVertexSet facets → (cohenMacaulayF2 facets ↔ connected facets ∧ vertexLinksCM facets))`. Supporting `counterexample` (line 190) and `annulus_firstHomology_nonzero` (line 179). 00000002729 `PR 1224 | | Connected 2-complex with all vertex links paths but H1 ≠ 0 refutes “CM iff connected + vertex links CM.”` - **issue**: none. The six facets \(014,034,125,145,023,235\) form a pure 2-dimensional complex on six vertices. Each vertex link is a path (e.g. \(\operatorname{lk}(0)=1\!-\!4\!-\!3\!-\!2\)), hence connected and 0-dimensional CM; every edge link is nonempty. The complex is connected along \(0\!-\!1\!-\!2\!-\!3\!-\!4\!-\!5\). The cycle \(z=[0,1]+[1,2]-[0,2]\) is supported on edges of the complex and is not a boundary: the functional \(c\) with \(c([0,2])=1,c([2,3])=-1,c([3,5])=1\) vanishes on every facet boundary but takes value \(-1\) on \(z\). Thus \(H_1\neq0\), so the complex is not CM over any field. The Lean formalizes the \(\mathbb F_2\) version with explicit chain coefficients and proves the counterexample and the failure of the local criterion. The filed clause is exactly the biconditional, and the refutation is a direct counterexample, not an invented interpretation. The report’s use of Reisner’s criterion is standard and the non-CM direction only needs \(CM\Rightarrow H_1=0\), which is immediate.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1224. The submission gives a complete, formalised disproof of conjecture 00000002729.
