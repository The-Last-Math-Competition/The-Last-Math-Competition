# Solution Review — Conjecture 00000007756 (PR 1340)

**Submission:** feiyuceng06-prog — `feiyuceng06-prog_submission_20261126111902`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007756; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "For fixed \(f(x)=x^2+1\) as \(p\) ranges over primes, the frequency of shapes with tail length exactly 1 converges to the explicit constant \(\lambda=3-4\log2\)."

**Decisive results.** `conjecture_00000007756_false` (Submission/Basic.lean:267): `(cycleLengthClause : Prop) : ¬ (TailFrequencyClaim ∧ cycleLengthClause)`, with `TailFrequencyClaim := Tendsto tailOneFrequency atTop (𝓝 (3 - 4 * Real.log 2))` | For \(f(x)=x^2+1\), maximum tail length one occurs only at \(p=5\); the frequency over primes is \(1/\pi(X)\to0\), not \(3-4\log2\). The alternative "contains a tail of length one" frequency tends to \(1\). under the natural "shape's tail length = maximum tail length" reading; `maxTailOne_iff_eq_five` proves the classification, and `tailOneFrequency_tendsto_zero` proves the limit. The report also refutes the occurrence reading. (If the intended statistic were a different per-vertex tail length, this would be a reading, but the filed "shapes with tail length" naturally refers to the graph's maximum tail.)

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1340. The submission gives a complete, formalised disproof of conjecture 00000007756.
