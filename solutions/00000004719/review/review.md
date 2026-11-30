# Solution Review — Conjecture 00000004719 (PR 1246)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001137`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004719; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The count of multiletter balanced words is finite with a rational generating function, and the denominator is given explicitly by Christoffel-type structures." (English; Chinese: "多字母平衡词的计数有限且母函数为有理".)

**Decisive results.** `Conjecture4719.disproof_Conjecture4719_TotalCountFinite_Multiletter : ¬ Conjecture4719_TotalCountFinite_Multiletter`, where `Conjecture4719_TotalCountFinite_Multiletter := ∀ k : Nat, 3 ≤ k → IsFiniteType { w : Word k // IsBalanced w ∧ UsesAllLetters k w }` (Main.lean:6438–6445). for the finiteness clause. The Lean proves `not_finite_surjBalancedWords` (Main.lean:703) for every alphabet size `k ≥ 1` via the periodic word `w[i]=i mod k`, which is balanced by `periodicWord_isBalanced` (Main.lean:661) and surjective by `periodicWord_usesAllLetters` (Main.lean:681). This is a direct, unconditional refutation of the printed finiteness claim. The paper's additional ternary (`k=3`) univariate irrationality theorem (main.tex Theorem 5.3) is not formalized in Lean (the Lean capstone `disproof_Conjecture4719_UnivariateRational_Ge3` only uses `k=5`), but that is ancillary: the literal finiteness clause is already refuted, so the conjecture is false as filed. No hypotheses, no `False.elim`, no truncated subtraction.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1246. The submission gives a complete, formalised disproof of conjecture 00000004719.
