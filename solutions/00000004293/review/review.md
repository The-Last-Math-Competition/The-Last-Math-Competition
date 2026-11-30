# Solution Review — Conjecture 00000004293 (PR 1256)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125005754`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000004293; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The maximal chain count of the subgroup lattice of a p-group is a quasi-polynomial in p, its period modulo p equals the logarithm of the order of the group and cannot be shortened further."

**Decisive results.** `Conjecture00000004293.cyclic_refutes_conjecture_all_k_ge_2 (k : Nat) (hk : 2 ≤ k) : let f := fun _ => 1; (∀ p hp, HasExactMaximalChains (CyclicPGroup p k hp) [cyclicMaxChain p k hp] ∧ ...) ∧ IsQuasiPoly 1 f ∧ ¬ HasDivisorMinPeriod IsQuasiPoly k f ∧ ¬ HasDivisorMinPeriod IsPrimeQuasiPoly k f ∧ ¬ HasDivisorMinPeriod IsPORC k f ∧ ¬ HasDivisorMinPeriod IsModPPeriodic k f ∧ ¬ HasStrictMinPeriod ...` (Main.lean:1681). For every `k ≥ 2`, the cyclic group `Z/p^k` has a unique maximal chain, so its count is the constant polynomial `1`, a quasi-polynomial of period 1 < k; `k` is neither a divisor-minimal nor strict-minimal period under any of the four period definitions. The Lean formalizes the actual subgroup lattice of `ZModGroup (p^k)` and proves the exact maximal-chain enumeration (`cyclic_hasExactMaximalChains`, Main.lean:858). The universal modulo-p congruence for arbitrary p-groups is formalized only for an abstract `GradedPGroupTree` (Main.lean:1549, 1583), and the non-abelian `G_d(p)` period formula is paper-only; neither is needed for the decisive cyclic counterexample. No vacuity: the group structure and subgroup predicates are concrete.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1256. The submission gives a complete, formalised disproof of conjecture 00000004293.
