# Solution Review — Conjecture 00000000546 (PR 1277)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125022855`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000546; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The depth-drop threshold of the numerical semigroup ⟨a, a+1, …, a+k⟩ equals ⌈a/k⌉ (a depth jump for symmetric gaps).”

**Decisive results.** `Conjecture00000000546/Main.lean:33` `theorem master_resolution_00000000546 {K : Type} [FieldCoeff K] {a k : Nat} (ha : 2 ≤ a) (hk : 1 ≤ k) (hka : k ≤ a - 1) : (IsAffineRegSeq1 … ∧ ∀ g, ¬ IsAffineRegSeq2 …) ∧ (IsBivarRegSeq2_UV … ∧ ∀ G, ¬ IsBivarRegSeq3_UVG …) ∧ (IsEliahouDepth (InIntervalSemigroup a k) (ceilDiv (a-1) k) ∧ (ceilDiv (a-1) k ≠ ceilDiv a k ↔ (a-1) % k = 0)) ∧ (HasSymmetricGaps … ↔ (k = 1 ∨ (a-2) % k = 0))` The report correctly observes that “depth-drop threshold” is not a standard invariant and examines the homological depth of the affine semigroup ring, the projective closure, tangent cones, toric powers, Eliahou’s combinatorial depth, and the symmetric-gap Veronese threshold. The affine and projective homological depths are constant (1 and 2), so there is no depth drop at ⌈a/k⌉. The true Eliahou depth is `⌈(a−1)/k⌉`; `counterexample_S3_1` (`Main.lean:56`) gives `S_{3,1}` with true depth 2 and conjectured `⌈3/1⌉ = 3`. The symmetric-gap jump occurs at `a ≡ 2 (mod k)`, while `⌈a/k⌉` has zero jump there. The Lean is unconditional over the parameter range and matches the report.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1277. The submission gives a complete, formalised disproof of conjecture 00000000546.
