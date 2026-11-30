# Solution Review — Conjecture 00000008545 (PR 1240)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001131`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008545; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The spectra of upper and lower uniform lattices are symmetric; and the minimal example of failure of uniformity is the 5-element nonmodular lattice.”

**Decisive results.** `Conjecture00000008545.conjecture_00000008545_false` (line 1502): a conjunction of: (I) a 4-element modular lattice failing global uniformity; (II) `N5Lat.InteriorUniform` plus a 5-element modular lattice failing interior uniformity; (III) a rank-upper-and-lower-uniform lattice with asymmetric Whitney and rank-covering spectra; (IV) a rank-upper-uniform lattice failing rank-lower-uniformity and multiset symmetry. 00000008545 `PR 1240 | | Under global uniformity B_2 (4 elements) fails, under interior uniformity N5 satisfies it, and under rank-uniformity B_2⊕1 is uniform with asymmetric spectrum.` - **issue**: none. The submission considers three standard regimes for “uniformity of element covering numbers”: - **Global non-extremal:** \(c^+\) constant on \(L\setminus\{\hat1\}\), \(c^-\) constant on \(L\setminus\{\hat0\}\). Every lattice of size \(\le3\) is globally uniform; \(B_2\) (4 elements, distributive/modular) has \(c^+(\hat0)=2\ne1=c^+(a)\), so it fails. Thus \(N_5\) is not the minimal failure. - **Strict interior:** \(N_5\) has all interior \(c^+=c^-=1\), so it satisfies uniformity; the 5-element distributive lattices \(B_2\oplus\mathbf1\) and \(\mathbf1\oplus B_2\) fail interior lower/upper uniformity. - **Graded rank-wise (Terwilliger):** \(B_2\oplus\mathbf1\) is rank-upper- and rank-lower-uniform but has Whitney spectrum \((1,2,1,1)\), not palindromic, and asymmetric rank-covering profile; the 7-element lattice \(L_7\) is rank-upper-uniform but fails rank-lower-uniformity and has unequal upper/lower covering-degree multisets. The Lean formalizes all these lattices, the covering-number definitions, the grading uniqueness, the global characterization of chains, and the four counterexample families. The master theorem is a conjunction of the regime refutations. The conjecture’s “evenness” is ambiguous, but the submission covers constancy, interior constancy, Hasse regularity, literal parity, and rank-wise constancy. No vacuity; the positive witnesses \(C_3\) and \(B_2\) are included.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1240. The submission gives a complete, formalised disproof of conjecture 00000008545.
