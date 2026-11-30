# Solution Review — Conjecture 00000007166 (PR 1281)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125023223`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007166; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The optimal constant is an explicit function of the condition ratio, and the minimum of the function is the harmonic mean.”

**Decisive results.** `Conjecture00000007166.lean:50` `theorem conjecture_00000007166_clause2_false {F : Type} [LinearOrderedField F] : IsMinValueOn kantorovichConst (fun κ => 1 ≤ κ) 1 ∧ ¬ (∀ M m, 0 < m → m ≤ M → IsMinValueOn kantorovichConst (fun κ => 1 ≤ κ) (harmonicMean M m)) ∧ …` The report proves the first clause: the optimal Kantorovich constant is `K(κ) = (κ+1)²/(4κ)`, and `K(κ) − 1 = (κ−1)²/(4κ) ≥ 0`, so the minimum on κ ≥ 1 is 1. The second clause “the minimum is the harmonic mean” is false under every natural reading: `HM(M,m) = 2Mm/(M+m)` depends on the scale and is not 1 except in degenerate cases; the Rayleigh quotient minimum is `m`, not HM; the reciprocal Wielandt–Kantorovich function has maximum 1 and no minimum on [1,∞). `conjecture_00000007166_resolved_over_Q` (`Conjecture00000007166.lean:91`) negates the compound formal conjecture. The Lean is unconditional over any linearly ordered field and matches the report.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1281. The submission gives a complete, formalised disproof of conjecture 00000007166.
