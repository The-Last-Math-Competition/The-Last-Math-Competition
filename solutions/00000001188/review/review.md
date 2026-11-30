# Solution Review — Conjecture 00000001188 (PR 1286)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125060924`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001188; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** 

**Decisive results.**  - **capstone:** `split_mu2_counterexample : (∀ a b, frobenius (a*b) = frobenius a * frobenius b) ∧ (fiberPoints false).length = 2 ∧ (fiberPoints true).length = 0 ∧ ¬ uniform_all_targets frobenius` (`lean/LangFibers.lean:134`). - **filed:** “The fibers of the Lang map x ↦ x^{−1}F(x) of an algebraic group over a finite field have uniform volume.” - **issue:** None for the literal all-fiber reading. `G = μ₂` over `F₃` is a genuine algebraic group over a finite field; its `F₃`-points are `{1,−1}`, Frobenius fixes both, so `L(x)=1` for both and the fiber over `1` has two points while the fiber over `−1` is empty. The Lean proves the group law, Frobenius compatibility (`x³`), exact counts, and the failure of a bijection between the two fibers; `mu2_points_over_f3` identifies the Boolean model with the roots of `u²=1`. The report is explicit that uniformity among nonempty fibers is a different, true statement; the filed text does not restrict to nonempty fibers.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1286. The submission gives a complete, formalised disproof of conjecture 00000001188.
