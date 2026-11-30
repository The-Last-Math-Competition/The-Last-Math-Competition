# Solution Review — Conjecture 00000007179 (PR 1316)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125143955`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007179; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "Simple eigenvalues are analytically perturbable, and the coefficient of the perturbation is the residual projection."

**Decisive results.** `Conjecture00000007179.conjecture_00000007179_clause2_false` (Conjecture00000007179.lean:82): `(∀ {n} {A0} {lam0} (D : SimpleEigenvalueKatoData n F A0 lam0), ¬ (∀ A1 : Mat n F, D.katoLambda A1 1 = matTrace (matMul D.Q A1))) ∧ (∃ A0 A1 lam0 D, ... λ1 ≠ ±tr(QA1) ...) ∧ (∃ A0 A1 lam0 D, v1 ≠ ±Q A1 v0 ∧ λ2 ≠ ±tr(P A1 Q A1) ∧ P1 ≠ ±Q ...)`. | For a simple eigenvalue the first-order coefficient is tr(P A₁), not tr(Q A₁); the filed "residual projection" reading is refuted unconditionally and fully formalized. The paper proves Clause 1 (analytic perturbability, all-orders Kato series, positive radius) and refutes Clause 2 under the literal reading Q = I−P. The universal theorem `universal_readingA_trace_impossible` shows the only matrix M with λ₁(A₁) = tr(M A₁) for all A₁ is P, and P ≠ Q. The concrete diag(2,0)/diag(1,0) witness gives λ₁ = 1 ≠ 0 = tr(QA₁). The Lean project also formalizes the Kato identities, the reduced resolvent, and the readings B–D. The only interpretive step is identifying "residual projection" with Q, which is the literal English and Chinese term (残余投影), not the Riesz/residue projection P.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1316. The submission gives a complete, formalised disproof of conjecture 00000007179.
