# Solution Review — Conjecture 00000008581 (PR 1341)

**Submission:** feiyuzeng2006 — `feiyuzeng2006_submission_20261126113222`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008581; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "… the solution of the inverse spectral problem is unique up to mirror symmetry (a mirror uniqueness law); uniqueness fails in the hole case …"

**Decisive results.** `conjecture_00000008581_false` (Submission/Basic.lean:671): `(P Q : Prop) : ¬ (P ∧ MirrorUniqueness ∧ Q)`, with `MirrorUniqueness` restricting to period-two matrices and a common two-band spectrum with four distinct endpoints | Two explicit period-two bilateral Jacobi matrices with coefficients \((a,c,b)= (1,4,0)\) and \((2,2,3)\) both have spectrum \([-5,-3]\cup[3,5]\), but their diagonals are \(0\) and \(\pm3\), so they are not related by any reflection/translation; mirror uniqueness fails. `first_spectrum` and `second_spectrum` prove both spectra equal `Complex.ofReal '' (Icc (-5) (-3) ∪ Icc 3 5)`; `no_site_relabeling` rules out every reflection/translation. The bands have positive length, so this is not the hole exception.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1341. The submission gives a complete, formalised disproof of conjecture 00000008581.
