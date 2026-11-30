# Solution Review — Conjecture 00000008435 (PR 1342)

**Submission:** feiyuzeng2006 — `feiyuzeng2006_submission_20261126121816`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008435; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "The parameters of the residual and derived designs are \((v-k,k-t,\lambda)\) and \((k,t,1)\)."

**Decisive results.** `conjecture_00000008435_false` (Submission/Basic.lean:215): `(R S : Prop) : ¬ (BlockParameterClaim ∧ R ∧ S) ∧ ¬ (PointParameterClaim ∧ R ∧ S)` | A symmetric \(2-(11,6,3)\) design has block-derived design \(2-(6,3,2)\) (index \(2\), not \(1\)) and point-derived design \(1-(10,5,3)\) (ten points, not \(k=6\)); both contradict the filed parameter triples \((v-k,k-t,\lambda)\) and \((k,t,1)\). `translated_design_parameters` proves the \(2-(11,6,3)\) design; `translated_block_parameter_failure` proves no block-derived design has index \(1\) for any block size; `translated_point_count` proves the point-derived design has \(10\ne6\) points. Both standard derivation conventions are covered.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1342. The submission gives a complete, formalised disproof of conjecture 00000008435.
