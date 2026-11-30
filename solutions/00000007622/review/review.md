# Solution Review — Conjecture 00000007622 (PR 1269)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125013826`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007622; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The conversion constant is the zero-divisor criterion and the norm-vanishing criterion is necessary and sufficient; the kernel of necessity is the isotropic vector of the quadratic form; and the minimal left ideal of zero divisors is the spinor module.”

**Decisive results.** `Conjecture00000007622/Disproof.lean:844` `theorem conjecture_00000007622_false_over_ordered_field (F : Type) [OrderedField F] : Conjecture00000007622CounterexampleBundle F` The bundle (`Disproof.lean:817–842`) is concrete and unconditional. Clause A is refuted by `x = 1 + ω₃` in `Cl_{0,3}`: `x` is a two-sided zero divisor but all canonical norms (`cliffordNormElem`, scalar norm, reversion, grade) are nonzero. Clause B is refuted by anisotropic `Cl_{1,0}`/`Cl_{0,3}` zero divisors with no isotropic vectors. Clause C is refuted by `Λ(F²)`, whose unique minimal left ideal is the 1-dimensional top exterior line, not a faithful spinor module. The ground instantiation over the self-constructed `QRat` (`Disproof.lean:872`) removes typeclass hypotheses. The report’s three clauses match the bundle; the fact that the bundle is a conjunction of refutations rather than one `¬ Conjecture` name is not a defect given the filed text’s undefined “conversion constant.”

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1269. The submission gives a complete, formalised disproof of conjecture 00000007622.
