# Solution Review — Conjecture 00000007607 (PR 1300)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125131823`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007607; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `conjecture_00000007607_disproved : (Cl3.rot90_e12 * Cl3.rev Cl3.rot90_e12 = 1 ∧ ... grade0 (rot90_e12 * rot90_e23) = 1/2 ∧ ... (product)^3 = −1) ∧ (bivecNormSq (−3/2 e12 + −4/2 e23) = 25/4 ∧ ... ≠ 49/4) ∧ (bracket e12 e23 ≠ 0) ∧ (Spin(4) commuting disjoint-plane failure) ∧ (∀ n ≥ 3, ...)` (`lean/Conjecture00000007607.lean:69`). - **filed:** “the logarithm sum of generators gives the rotation angle; the spectrum of the sum is angle additivity; and the verification of the angle additivity is the Lie bracket identity.” - **issue:** None. In `Cl₃,₀`, the two 90° rotors `R₁ = (1−e₁₂)/√2` and `R₂ = (1−e₂₃)/√2` compose to a rotor with scalar part `1/2` and cube `−1`, i.e. a 120° rotation, not the naive `90°+90° = 180°`. The log-sum `B₁+B₂` has norm `π√2/4`, so `2‖B₁+B₂‖ = π/√2 ≈ 127.28°`, not 120° or 180°. `[e₁₂,e₂₃] = 2e₁₃ ≠ 0` is the BCH obstruction. The Lean proves the `Cl₃` identities and the `Cl₄⁺` commuting disjoint-plane double-rotation failure (`(B₁+B₂)²` has a nonzero grade-4 term).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1300. The submission gives a complete, formalised disproof of conjecture 00000007607.
