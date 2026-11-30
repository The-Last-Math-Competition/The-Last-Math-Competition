# Solution Review — Conjecture 00000000354 (PR 1228)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124195406`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000000354; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “The Gram-determinant chain of a KZ basis of E8 is an explicit sequence of powers of two; and the generating function of the sequence is rational.”

**Decisive results.** `E8Gram.secondGramNotPowerOfTwo` (line 379): `(u v : Vector) (h : KZPrefix u v) (n : Nat) : gram u v / 16 ≠ (2 : Int)^n`. Supporting `everyKZSecondGram` (line 366): `KZPrefix u v → gram u v / 16 = 3`; `explicitKZPrefix` (line 363). 00000000354 `PR 1228 | | Every KZ prefix in E8 has second Gram determinant 3, not a power of two.` - **issue**: none. The Lean models \(E_8\) in doubled coordinates as vectors whose coordinates have a common parity and whose sum is \(0 \bmod 4\). It proves every nonzero lattice vector has squared norm at least 8 (Euclidean 2), that a shortest first vector has squared norm 8, and that for any shortest \(u\) there is a lattice vector \(v\) of squared norm 8 with inner product 4. The projected second squared length is bounded below by \(3/2\) (doubled Gram \(\ge 48\)), and the neighbor attains it. `KZPrefix` encodes exactly the first-two-vector KZ minimization properties: \(u\) shortest nonzero, \(v\) minimizing the projected length among vectors with nonzero projection to \(u^\perp\). The theorem proves the rank-two Gram determinant is \(48/16=3\) for every such prefix, hence never a power of two. The report proves the explicit prefix extends to a full KZ basis by a standard saturation/greedy argument. The counterexample to the “powers of two” clause is unconditional and does not need the full chain. No vacuity: `explicitKZPrefix` is a concrete pair.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1228. The submission gives a complete, formalised disproof of conjecture 00000000354.
