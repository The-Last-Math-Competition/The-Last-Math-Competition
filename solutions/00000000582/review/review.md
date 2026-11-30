# Solution Review — Conjecture 00000000582 (PR 1333)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125181641`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000582; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "The relation formula \(h_i = \sum_j b_{ij}\chi_j\) between the h-vector and the coefficients of the characteristic polynomial involves an explicit integer matrix (of Stirling type)."

**Decisive results.** `no_coefficient_rule` (Bergman.lean:97): `¬ ∃ rule : List Int → List Int, ∀ c, SimpleRankThree c → rule (characteristicCoefficients c) = fineH c` | Two explicit rank-three rational matroids have the same characteristic polynomial \(t^3-6t^2+12t-7\) but different fine Bergman \(h\)-vectors \((1,14,7)\) and \((1,13,7)\); Lean proves no function of the characteristic coefficients can produce the \(h\)-vector. Caveat: the report cites Ardila–Klivans for the identification of the fine Bergman complex with the order complex of proper flats; that identification is not formalized, but the combinatorial counterexample (same characteristic coefficients, different order-complex \(h\)) is complete and the cited result is standard. The Lean theorem is stronger than a fixed-matrix obstruction.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1333. The submission gives a complete, formalised disproof of conjecture 00000000582.
