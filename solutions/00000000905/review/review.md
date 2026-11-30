# Solution Review — Conjecture 00000000905 (PR 1306)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125133729`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000905; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "The characteristic polynomial of the second-adjacency matrix of the principal graph of a finite-depth subfactor is a product of cyclotomic polynomials."

**Decisive results.** `Conjecture905.characteristic_polynomials` (Conjecture905.lean:146): `characteristicPolynomial squaredAdjacency = [0,0,9,-6,1] ∧ characteristicPolynomial distanceTwoAdjacency = [0,-2,-3,0,1] ∧ ...`; `Conjecture905.two_and_three_are_not_roots_of_unity` (Conjecture905.lean:106). | D4 is a standard finite-depth principal graph, and its second-adjacency characteristic polynomial has root 3, so it is not a product of cyclotomic polynomials; the Lean computation checks the decisive graph fact. The Lean model `starAdjacency` is D4 with center 0 and leaves 1,2,3; `squaredAdjacency` has char poly t²(t−3)² and `distanceTwoAdjacency` has t(t−2)(t+1)². Root 3 (resp. 2) is not a root of unity, so neither polynomial is a product of cyclotomic polynomials. The report's realization of D4 as the principal graph of the index-3 group subfactor R ⊂ R⋊C₃ is a standard construction sketched in §1 and cited to Izumi; that part is prose, but the decisive arithmetic is fully formalized. The first clause is refuted for both natural readings of "second-adjacency" (A² and distance-2).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1306. The submission gives a complete, formalised disproof of conjecture 00000000905.
