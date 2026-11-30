# Solution Review — Conjecture 00000008546 (PR 1272)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125015247`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008546; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The maximum of orbit antichains under symmetric group actions is the symmetrized Sperner number; and its difference from the classical Sperner number is of logarithmic order.”

**Decisive results.** `OrbitSperner/Counterexamples.lean:1169` `theorem conjecture_00000008546_disproved : (∀ n, … midLayer … ∧ setCard (midLayer n) = spernerNum n) ∧ ¬ IsLogOrder (fun _ => 0) ∧ (∀ n reps, … reps.length ≤ 1) ∧ ¬ IsLogOrder (fun n => spernerNum n - 1) ∧ …` The Lean formalizes both standard size conventions. In the invariant-antichain model the middle layer is S_n-invariant and has the full classical Sperner number, so the deficit is identically 0; `¬ IsLogOrder (fun _ => 0)` holds because `IsLogOrder` requires a positive lower bound `log₂ n ≤ c₁·D(n)`. In the quotient-poset model every orbit antichain has size ≤ 1 and the deficit is `spernerNum n − 1`, which is exponential; `sn_orbit_deficit_not_logOrder` proves it is not Θ(log n). Thus the filed “logarithmic order” clause fails in every natural model. `IsLogOrder` is explicitly defined as a two-sided Θ(log n) predicate (`Counterexamples.lean:972–975`), so the refutation is not a strawman.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1272. The submission gives a complete, formalised disproof of conjecture 00000008546.
