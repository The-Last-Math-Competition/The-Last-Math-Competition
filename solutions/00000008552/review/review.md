# Solution Review — Conjecture 00000008552 (PR 1244)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125001135`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000008552; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** `verify.py` exited 0.

## Semantic audit

**Conjecture as filed.** “The number of order-preserving maps of a chain product lattice is an explicit product of multinomial coefficients; the product is of MacMahon type.”

**Decisive results.** `Conjecture00000008552.conjecture_00000008552_order_polynomial_disproved` (line 3508): `(¬ ∀ dims, ValidChainDims dims → ∃ f, OrderPolyCounts dims f ∧ IsPureMultinomialPolyProd f) ∧ (¬ ∀ dims, … IsMacMahonMultinomialQuotient f) ∧ (¬ ∀ dims, … IsRationalLinearRatio f)`. Supporting `conjecture_00000008552_pointwise_disproved` (line 3546). 00000008552 `PR 1244 | | Ω(C2³,m) has an irreducible quartic factor, so it is not a MacMahon-type rational-linear product; Ω(C2³,4)=887 is prime.` - **issue**: none. The Lean proves the exact order polynomial \[ \Omega(C_2^3,m)=\frac{m(m+1)(m+2)(m+3)(2m^4+12m^3+25m^2+21m+10)}{1680}. \] The quartic factor \(Q(m)=2m^4+12m^3+25m^2+21m+10\) is irreducible over \(\mathbb Q\): the substitution \(u=2m+3\) gives \(8Q=(u^2-2)^2+31=u^4-4u^2+35\), which has no rational linear or quadratic factor. Every polynomial multinomial coefficient is a product of linear factors over \(\mathbb Q\), so \(\Omega(C_2^3,m)\) cannot be a pure product of multinomials, a MacMahon-type quotient, or any rational-linear ratio in \(m\). The Lean formalizes the polynomial identity, the sum-of-squares positivity, the irreducibility, and the impossibility theorem. Independently, \(\Omega(C_2^3,4)=887\) is prime, so no product of genuine multinomials equals it; and the naive \(d\)-dimensional rank-box product \(500/3\notin\mathbb Z\) at \((C_2^3,3)\) and \((C_2^4,2)\). The counterexample is faithful and non-vacuous; the positive 1-chain and 2-chain MacMahon cases are proved as witnesses.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1244. The submission gives a complete, formalised disproof of conjecture 00000008552.
