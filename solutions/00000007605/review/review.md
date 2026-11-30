# Solution Review — Conjecture 00000007605 (PR 1299)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125131820`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007605; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `conjecture_00000007605_refuted (F) [FormallyRealField F] : (PinIrreducible ... ClQuat.Q02 (spinorH F) ∧ ... ¬ IsCommAlg (pinEndAlg ...) ∧ ¬ Nonempty (AlgIso ... (realAlg F)) ∧ ... ) ∧ (PinIrreducible ... Cl10.Qpos (spinorPlus F) ∧ PinIrreducible ... (spinorMinus F) ∧ ¬ Nonempty (PinIso ...)) ∧ (kernel vs center) ∧ (infinite group dual)` (`lean/Conjecture00000007605.lean:38`). - **filed:** “the conversion constant is the representation classification of spinors with the unique type of irreducible representations; the spectrum is finite with count two (real and complex); and the kernel of uniqueness is the Clifford center.” - **issue:** None for the first two substantive clauses. `Pin⁺(1,0)` has two non-isomorphic 1-dimensional irreps (`e₁ ↦ ±1`), so “unique type of irreducible representations” is false. `Cl₀,₂⁺(F) ≅ H(F)` has a unique irreducible spinor module whose endomorphism algebra is `H(F)`, a division algebra not isomorphic to `F` or `C(F)`, so the “count two (real and complex)” spectrum is false. The paper’s Pin–Clifford span theorem (`Pin` spans `Cl`, so Pin-invariant subspaces are Clifford-invariant) justifies identifying Pin spinor modules with Clifford modules. The Lean proves these concrete facts unconditionally; the “kernel of uniqueness” clause is an interpretation, but the conjunction is already false on the first two clauses.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1299. The submission gives a complete, formalised disproof of conjecture 00000007605.
