# Solution Review — Conjecture 00000007601 (PR 1271)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125014950`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007601; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The product decomposes into symmetric plus antisymmetric parts … the symmetric part is inner-product type; the antisymmetric part is outer-product type; and the orthogonality of the decomposition is given by the metric.”

**Decisive results.** `CliffordDecomp/Counterexamples.lean:479` `theorem clifford_product_decomp_conjecture_false : ¬ CliffordProductDecompConjecture` `CliffordProductDecompConjecture` (`Counterexamples.lean:441–450`) is the unqualified reading: for all X,Y, `symPart` is one of the standard contractions, `antisymPart` is the wedge, and the metric pairing of the two parts vanishes. It is refuted in `Cl_{2,0}` by `X = e1`, `Y = e1e2`: `X Y = e2`, `symPart = 0`, `antisymPart = e2`, while `wedge e1 (e1e2) = 0`. Thus the antisymmetric part is a contraction, not an outer product. The report also proves the positive vector case (`S(u,v)=B_Q(u,v)`, `A(u,v)=u∧v`), so the dichotomy is faithful to the filed text, which does not restrict “the product” to grade-1 vectors.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1271. The submission gives a complete, formalised disproof of conjecture 00000007601.
