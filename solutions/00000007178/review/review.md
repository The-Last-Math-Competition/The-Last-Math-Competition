# Solution Review — Conjecture 00000007178 (PR 1323)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125171605`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007178; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** "The combinatorial characterization of minimum-rank completion holds, and the obstruction of the characterization is the parity of cycles."

**Decisive results.** `Conjecture00000007178.conjecture_00000007178_complete_refutation` (Conjecture00000007178.lean:75): `(PartialMatrix.SamePattern (P_C6_plus F) (P_C6_alpha (-1)) ∧ LocallyRankAtMost F 1 ... ∧ IsMinCompletionRank F (P_C6_plus F) 1 ∧ IsMinCompletionRank F (P_C6_alpha (-1)) 2) ∧ (IsMinCompletionRank F (S_C4_plus F) 1 ∧ IsMinCompletionRank F (S_C4_minus F) 2 ∧ IsMinSymCompletionRank F (S_C4_minus F) 3 ∧ ... C5/C6 ... ) ∧ (free-diagonal C4/butterfly) ∧ (Haemers C6 vs complement)`. | The C6/C4/C5/butterfly examples directly refute cycle parity as the obstruction, and the Lean formalizes the decisive matrix-completion computations. The `E_C6` example uses an incomplete chordless even 6-cycle (zero odd cycles) on which the partial matrix is locally rank ≤ 1 but has minimum completion rank 1 vs 2 depending on the specified corner entry; the `S_C4^-` and `S_C5^-`/`S_C6^-` examples show both even and odd cycles obstruct rank-1 completion; the free-diagonal butterfly has only odd cycles but still obstructs. These are standard formulations of minimum-rank completion and are sufficient to refute "the obstruction is the parity of cycles." The Lean project formalizes the exact patterns, local rank conditions, and minimum ranks over arbitrary fields (with char ≠ 2 where needed), and `field_separation` covers F₃/F₄. The "combinatorial characterization" clause is vaguer, but the cycle-parity clause is literally false.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1323. The submission gives a complete, formalised disproof of conjecture 00000007178.
