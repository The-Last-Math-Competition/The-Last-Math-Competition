# Solution Review — Conjecture 00000001061 (PR 1223)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261124150000`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001061; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** “The parity of the number of its finite-field points is always given explicitly by the sign of the discriminant of the quadratic character; and the kernel of the explicit formula is Euler’s criterion.”

**Decisive results.** `Conjecture1061.no_projective_parity_from_discriminant_sign` (line 70): `¬ ∃ predict : Int → Nat, ∀ c : F5, pointCount c % 2 = predict (quadraticCharacter (discriminant c))`. Companion `no_affine_parity_from_discriminant_sign` (line 81) is the affine version. 00000001061 `PR 1223 | | Two explicit genus-2 curves over F5 share the same discriminant quadratic character but have opposite point-count parities.` - **issue**: none. The two curves are \(C_0:y^2=x^5-x\) and \(C_{-1}:y^2=x^5-x-1\) over \(\mathbb F_5\). Both are smooth genus-2 hyperelliptic curves. The Lean computes the formal derivative as the constant \(4\), so the monic discriminant formula gives \(\operatorname{disc}=4\) for both; the quadratic character of \(4\) is \(+1\) for both. The Lean enumerates the affine fibres: 5 points for \(C_0\), 10 for \(C_{-1}\), plus one point at infinity in each chart, giving 6 and 11. The theorem rules out any function of the discriminant character that would predict parity. The report’s reading — a single “sign of the discriminant” — is the natural one for the filed phrase, and the computation also covers the “discriminant of the quadratic in \(y\)” reading because \(\operatorname{disc}(4f)=4^8\operatorname{disc}(f)\). No conditional hypotheses, no vacuity. The only mild caveat is that the Lean does not formalize smoothness/genus, but the report proves these directly and the counterexample does not depend on them beyond the word “hyperelliptic,” which is visibly satisfied by the affine equations.

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1223. The submission gives a complete, formalised disproof of conjecture 00000001061.
