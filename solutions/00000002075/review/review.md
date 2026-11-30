# Solution Review — Conjecture 00000002075 (PR 1231)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124201409`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000002075; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “The shortest morphism-representative length of the Lawvere theory of groups is polynomial in the target degree (concretely ≤ d⁴); the bound is controlled by the resolution strategy of composite words.”

**Decisive results.** `C2075.no_eventual_target_bound` (line 161): `¬ ∃ bound : Nat → Nat, ∃ d₀ : Nat, ∀ d, d₀ ≤ d → ∀ target : Fin d → Term, ∃ representative, SameTupleMorphism representative target ∧ tupleCost occurrences representative ≤ bound d`. Supporting `unbounded_at_each_positive_target` (line 153) and `termTuple_cost_lower` (line 120). 00000002075 `PR 1231 | | The morphisms (x^N,1,…) have shortest representative length exactly N, so no target-only polynomial bound exists.` - **issue**: none. The Lean models the group Lawvere theory by a term language with one generator, identity, inverse, and product, and interprets terms in every group via `GroupModel`. `SameUnaryMorphism` is semantic equality in all groups; `SameTupleMorphism` is componentwise. For the target \((x^N,1,\ldots,1)\colon 1\to d\), evaluation in \((\mathbb Z,+)\) at \(x=1\) gives \(N\), and every generator occurrence contributes at most \(1\) in absolute value, so any representative has at least \(N\) generator occurrences. The word \(x^N\) attains \(N\). `unbounded_at_each_positive_target` shows that for every target degree \(d\) and every bound there is a target requiring more than that bound; `no_eventual_target_bound` rules out any eventual bound depending only on the target degree. This directly disproves the claimed \(d^4\) bound. The report also discusses composition encodings and a finite-alphabet counting argument; the Lean’s term encoding is a faithful standard presentation of the group Lawvere theory. No vacuity.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1231. The submission gives a complete, formalised disproof of conjecture 00000002075.
