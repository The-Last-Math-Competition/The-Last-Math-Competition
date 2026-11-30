# Solution Review — Conjecture 00000002223 (PR 1241)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001132`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000002223; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The diameter of its zero-divisor graph is at most three; and the spectral condition on ideals attaining three is given by prime chains of length two.”

**Decisive results.** `Conjecture2223.disproof_necessity_anyStrictChain` (line 2684) and `disproof_sufficiency_exactHeight2` (line 2691); supporting `counterexampleDupFamily_hasDiameter_three` (line 1255). 00000002223 `PR 1241 | | Boolean duplication has diameter-3 zero-divisor graph but no prime chains, and integral-domain duplication has diameter 2 even at height 2.` - **issue**: none. The submission proves the positive clause (Anderson–Livingston: every zero-divisor graph has diameter \(\le3\)) from first principles. It then refutes the spectral clause in both directions: - **Necessity fails:** For \(R_0=\mathbb F_2\times\mathbb F_2\) and \(P_0=\{0\}\times\mathbb F_2\), the amalgamated duplication is isomorphic to \(\mathbb F_2^3\), a Boolean ring. Its zero-divisor graph is the 3-sunlet: a triangle of weight-1 vertices with a leaf on each, diameter 3. But \(\operatorname{Spec}(R_0)\) and \(\operatorname{Spec}(R_0\bowtie P_0)\) are Boolean spectra with only maximal ideals, so they contain no strict inclusion of primes at all. The same is proved for the infinite family \(R^{(m)}=\mathbb F_2^{m+2}\). - **Sufficiency fails:** For any integral domain \(D\) and nonzero prime \(P\), the duplication's zero-divisors are exactly \((0,p)\) and \((p,0)\) for \(p\in P\setminus\{0\}\), forming a complete bipartite graph of diameter 2. At \(D=\mathbb F_2[x,y]\), \(P=(x,y)\) has exact height 2 via \((0)\subsetneq(x)\subsetneq(x,y)\), yet the duplication's zero-divisor graph has diameter 2. The Lean formalizes the ring construction, the Boolean spectrum theorem, the infinite family, the integral-domain theorem, and the exact height-2 witness. The eight formalized variants of “prime chain of length 2” are all refuted. The counterexample is direct and non-vacuous.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1241. The submission gives a complete, formalised disproof of conjecture 00000002223.
