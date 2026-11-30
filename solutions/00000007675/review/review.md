# Solution Review — Conjecture 00000007675 (PR 1237)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001128`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000007675; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “v_p([n choose k]_p) = Σ_j (⌊n/p^j⌋ − ⌊k/p^j⌋ − ⌊(n−k)/p^j⌋ − carry_j(k,n−k)); and the alternative LCM-expression holds only when p ≤ n−k.”

**Decisive results.** `Conjecture00000007675.conjecture_00000007675_disproved` (line 1279): `¬ Conjecture00000007675Statement`. Supporting `every_prime_refutes_both_directions_lcmExpr1` (line 1236) and `all_eight_parsings_refuted_both_directions` (line 1290). 00000007675 `PR 1237 | | At (p,n,k)=(3,2,1) the LCM expression and the valuation both vanish although p > n−k, refuting the “only when” clause.` - **issue**: none. The definition substitutes \(q=p\) and takes the \(p\)-adic valuation. The Lean proves the Gaussian binomial \([n\choose k]_q\equiv1\pmod q\) for all \(q\), hence \(v_p([n\choose k]_p)=0\) for every prime \(p\). It also proves Kummer’s termwise identity, so the first clause is \(0=0\) under the standard 1-indexed carry convention. The second clause is refuted at \((p,n,k)=(3,2,1)\): \(\operatorname{lcm}(2)=2\), \(k!(n-k)!=1\), \(\lfloor\log_3 2\rfloor=0\), and \(v_3([2\choose1]_3)=v_3(3)=0\), while \(p=3>1=n-k\). The Lean formalizes the exact floor logarithm, the interval LCM, and the universal statement that no function of the form considered can satisfy “only when.” It also refutes all eight natural parsings and both directions. The result is a direct counterexample to the filed “only when” clause; the first clause being true under the standard convention does not rescue the conjunction. No vacuity.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1237. The submission gives a complete, formalised disproof of conjecture 00000007675.
