# Solution Review — Conjecture 00000002731 (PR 1232)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124202034`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000002731; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “A dimension-preserving surjection from a d-complex onto a simplex exists by the graded chromatic number criterion, the chromatic number being the maximal ascending segment of the h-vector.”

**Decisive results.** `Conjecture2731.no_h_vector_criterion` (line 171): `¬ ∃ criterion : List Int → Prop, ∀ complex : Complex1 4, HasSpanningPath complex → (criterion (hVector complex) ↔ (∃ k, HasOntoSimplex complex k))`. Companion `no_h_vector_chromatic_formula` (line 183). 00000002731 `PR 1232 | | Two 1-complexes with the same h-vector have different chromatic numbers and different dimension-preserving surjection behavior.` - **issue**: none. The two complexes are the 4-cycle \(C\) with edges \(01,12,23,03\) and the triangle-with-pendant \(T\) with edges \(01,02,12,23\). Both are connected, pure 1-dimensional, have \(f_0=4\), \(f_1=4\), and h-vector \((1,2,1)\). Their chromatic numbers are 2 and 3. A dimension-preserving map to a simplex with an edge must land in a 1-simplex; for \(C\), a proper 2-coloring maps every edge onto the target edge, so it is onto; for \(T\), the triangle forces 3 colors, so no dimension-preserving map to a 2-vertex target exists. The Lean defines `HasOntoSimplex` via a source face mapping onto the full target vertex set and proves the target must be a 1-simplex when the source has an edge. The theorem rules out any criterion depending only on the h-vector. The filed clause explicitly says the chromatic number is “the maximal ascending segment of the h-vector”; for \((1,2,1)\) that segment is \((1,2)\), which agrees with \(\chi(C)=2\) but not \(\chi(T)=3\). The refutation is direct and faithful.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1232. The submission gives a complete, formalised disproof of conjecture 00000002731.
