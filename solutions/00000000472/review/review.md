# Solution Review — Conjecture 00000000472 (PR 1245)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001136`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000472; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The multivariate Eulerian polynomial A_α(t) has all real simple roots if and only if α is a piecewise-constant index (an explicit criterion, programmable for small indices).”

**Decisive results.** `Conjecture00000000472.disproof_conjecture472_multiset_anyProper` (line 5549): `{C : List Nat → Prop} (hC : IsProperCriterion C) : ¬ (∀ α : List Nat, ValidMultiIndex α → (Poly.HasAllRealSimpleRoots (eulerianPoly α) ↔ C α))`. Supporting `multiset_allRealSimple` (line 5139). 00000000472 `PR 1245 | | Multiset Eulerian polynomials have all real simple roots for every positive multi-index, so any nontrivial piecewise-constant criterion fails.` - **issue**: none. The submission defines the multiset Eulerian polynomial \(A_\alpha^{\mathrm{ms}}(t)=\sum_w t^{\mathrm{des}(w)}\) over multiset permutations of \(1^{\alpha_1}\cdots m^{\alpha_m}\), and proves by Simion’s differential recurrence and a master interlacing lemma that for **every** positive multi-index \(\alpha\), \(A_\alpha^{\mathrm{ms}}\) has exact degree \(|\alpha|-\max\alpha_i\), positive leading coefficient, and that many distinct negative simple real roots. The master interlacing operator \(Q=t(1-t)P'+(r+st)P\) preserves strict negative-root interlacing when \(s\ge d\), and increases the degree by one when \(s>d\). The recurrence is proved combinatorially by an insertion–deletion argument. Thus \(\alpha=(1,2)\), which is strictly increasing and not piecewise constant under any nontrivial definition, yields \(A_{(1,2)}=1+2t\), with the simple real root \(-1/2\). This refutes the “only if” direction for every proper piecewise-constant criterion. The submission also treats the multiple-polylogarithm Eulerian polynomials, the shifted \(tA_\alpha\), the weak-descent version, and the Savage–Schuster \(E_\alpha\), showing bidirectional failures under alternative conventions. The Lean formalizes a large constructive real/complex/polynomial development, the Simion recurrence, the interlacing theorem, the universal real-simplicity theorem, and the schema-level refutation for any proper criterion. No vacuity: positive witnesses \(A_{(1,1)}=1+t\) and the non-real-root polynomial \(1+t^2\) are included.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1245. The submission gives a complete, formalised disproof of conjecture 00000000472.
