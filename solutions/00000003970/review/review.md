# Solution Review — Conjecture 00000003970 (PR 1334)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125190802`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000003970; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "There exist two graphs whose counts of all connected subgraphs coincide while their adjacency spectra differ; the minimal vertex number for such a separation is 6 or 7, and all cases can be completely enumerated."

**Decisive results.** `resolution_reading_I_induced_order_vector` (Conjecture00000003970.lean:78): `(∀ n ≤ 4, ¬ HasInducedOrderSeparation n) ∧ HasInducedOrderSeparation 5 ∧ (∃ connected G₁ G₂, connInducedVec G₁ = connInducedVec G₂ ∧ charPoly G₁ ≠ charPoly G₂) ∧ …`; `resolution_reading_II_edge_subgraph_order_vector` (line 98): `(∀ n ≤ 7, ¬ HasEdgeSubgraphOrderSeparation n) ∧ HasEdgeSubgraphOrderSeparation 8 ∧ …` | Under both natural order-vector readings the minimal separation order is not 6 or 7: connected induced vectors separate at \(n=5\), connected edge-subset vectors separate at \(n=8\); Lean proves both exhaustive lower bounds. The first-sentence definition is an order-indexed subgraph count, so reading II (non-induced connected edge-subset subgraphs by order) is the literal one; reading I (induced) is the other standard one. Both give minima outside \(\{6,7\}\). The isomorphism-class reading is also refuted (no separation at any \(n\)).

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1334. The submission gives a complete, formalised disproof of conjecture 00000003970.
