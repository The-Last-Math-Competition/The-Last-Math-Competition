# Solution Review — Conjecture 00000007603 (PR 1273)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125020445`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007603; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The conversion constant is the norm law of the product, the norm always equaling the bound of the quadratic-form product; … the tight example of equality is vector pairs.”

**Decisive results.** `CliffordNormConjecture.lean:60` `theorem conjecture_00000007603_refuted : (∀ (R) [OrderedCommRing R] (m), ¬ (∀ x y : Cl R (eucSig R (m+1)), l2NormSq (mul x y) ≤ l2NormSq x * l2NormSq y) ∧ …) ∧ …` The capstone is unconditional and refutes the unqualified norm law. In `Cl_{n,0}`, `X = 1 + e1` has `l2NormSq X = 2` and `X² = 2 + 2e1` has `l2NormSq = 8`, so `‖X²‖² = 8 > 4 = ‖X‖²‖X‖²`; submultiplicativity and equality both fail. In indefinite `Cl_{1,1}`, isotropic vector pairs `u = e1+e2`, `v = e1−e2` have `Q(u)=Q(v)=0` but `uv ≠ 0`, directly refuting the “vector pairs are the tight equality case” clause. The report also proves the positive Euclidean vector-pair/versor theorem. The filed “always” is unqualified, so this is a faithful disproof, not merely a refutation of a new reading.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1273. The submission gives a complete, formalised disproof of conjecture 00000007603.
