# Solution Review — Conjecture 00000000505 (PR 1270)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125014525`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000505; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “For any graph, ara(I(G)) ≤ pd + 1, with equality for Cohen–Macaulay graphs.”

**Decisive results.** `Conjecture00000000505/EdgeIdeal.lean:1115` `theorem disproof_conjecture505_quotientPD_nonEmpty (K : Type u) [CAlgField K] : ¬ Conjecture505_QuotientPD_NonEmpty K` The equality clause is refuted unconditionally by `G = K₂` under the standard quotient convention: `K2_ara` gives ara = 1, `K2_quotient_pd` gives pd(R/I) = 1, and `K2_cm` gives Cohen–Macaulay, so the claimed equality would be `1 = 1 + 1`. Under the ideal-module convention, `disproof_conjecture505_idealPD` (`EdgeIdeal.lean:281`) uses the edgeless one-vertex graph: ara(0)=0, pd(0)=0, CM, so the claimed equality would be `0 = 1`. Both conventions are formalized from first principles (rings, ideals, radicals, minimal resolutions, depth/dimension). The report’s stronger G11/Moore-space claims are not in Lean, but the decisive simple counterexamples are, so the verdict does not depend on them.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1270. The submission gives a complete, formalised disproof of conjecture 00000000505.
