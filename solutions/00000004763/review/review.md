# Solution Review — Conjecture 00000004763 (PR 1276)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125022552`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004763; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “Their conversion is always a low-order rational combination with coefficients given by weighted crossing pair counts; the first two nontrivial conversion coefficients are 1 and −1; the conversion matrix is invertible over the field of rational functions, with finite bandwidth of the inverse (finite bandwidth of the Stirling-type triangle).”

**Decisive results.** `Conjecture00000004763.lean:61` `theorem conjecture_00000004763_disproof : (∀ D, (∃ n, 2*D < n ∧ ∀ P Q, … classicalToFree … ≠ evalPolyZ D P t / evalPolyZ D Q t) ∧ …) ∧ (¬ ∃ W, ∀ p, … forwardPartitionWeight p = W (blockLengths p) (crossingPairCount p)) ∧ …` The capstone is unconditional and refutes each clause with exact integer computations. Clause 1: along the Gaussian/Wigner rays the order-2d conversion has homogeneous degree d, so no bounded-degree rational function of degree ≤ D represents it for all n. Clause 2: partitions of {1,…,8} with the same block-size signature and the same crossing-pair count have different weights, so the weight is not a function of those data. Clause 3: the first two nontrivial coefficients are (1,5) in c→κ and (−1,−5) in κ→c, not (1,−1). Clause 4: `matInv stirling2`, `matInv narayana`, `matInv T_clToFr`, `matInv T_frToCl`, and the moment-recurrence matrices all fail finite lower bandwidth; the Stirling inverse has nonzero entries at unbounded distance. The report’s table and the Lean names match.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1276. The submission gives a complete, formalised disproof of conjecture 00000004763.
