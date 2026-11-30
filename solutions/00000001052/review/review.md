# Solution Review — Conjecture 00000001052 (PR 1258)

**Submission:** gaochengzhecpu — `gaochengzhecpu_submission_20261125010528`  
**Reviewer:** independent competition reviewer  
**Date:** 2026-11-30

## Checklist results

- **Eligibility and scope.** The submission uses the correct personal folder for conjecture 00000001052; the conjecture was open in the audited metadata, and the pull request changed no conjecture, README, leaderboard, metadata, or other file.
- **Report and PDF.** The complete official statement of the conjecture, the LaTeX report, and the submitted PDF were read in full. The LaTeX source was independently recompiled with `pdflatex`; it compiled cleanly, and the theorem statements in the submitted PDF match the source and the Lean declarations.
- **Lean project.** The submission's Lean project was rebuilt from a clean copy of the frozen sources with its own module names, `lakefile`, lean-toolchain `leanprover/lean4:v4.19.0` (Std only). The build completed with no `sorry`, no `native_decide`, no custom `axiom`/`constant`, no `unsafe`, `opaque`, `extern` or `implemented_by` declaration.
- **Axiom audit.** The transitive axiom set of the decisive declarations is contained in {`propext`, `Classical.choice`, `Quot.sound`}; no `sorryAx` is reachable.
- **Auxiliary code.** No additional auxiliary computation was required.

## Semantic audit

**Conjecture as filed.** "It is the unique maximal curve of genus (q−1)²/4: every q-maximal curve of genus (q−1)²/4 is isomorphic to H_q."

**Decisive results.** `Conjecture1052.counterexample_data : smoothPlaneGenus 3 = conjecturedGenus 3 ∧ smoothPlaneGenus 3 = 1 ∧ smoothPlaneGenus 4 = 3 ∧ pointCount ellipticEquation = 16 ∧ pointCount ellipticEquation = hasseWeilUpperBound 3 (smoothPlaneGenus 3) ∧ pointCount hermitianEquation = 28 ∧ pointCount ellipticEquation ≠ pointCount hermitianEquation` (Conjecture1052.lean:105). for the uniqueness clause. For `q=3`, the filed genus is `(3−1)²/4=1`; `E: Y²Z = X³−XZ²` over `F_9` has 16 points, genus 1, and attains the Hasse–Weil bound `9+1+2·1·3=16`, while the filed `H_3: Y³Z+YZ³=X⁴` has genus 3 and 28 points. Thus `E` is a maximal genus-1 curve not isomorphic to `H_3`. The Lean formalizes `F_9`, the projective charts, the point counts, and the numerical Hasse–Weil equality; the paper proves smoothness and uses the standard plane-curve genus formula and Hasse–Weil bound. (The Lean does not itself formalize the Hasse–Weil theorem or the genus formula; those are standard paper-level inputs. The filed definition is also internally inconsistent — `H_3` is not genus 1 — which the submission exploits literally.)

**Report correspondence.** The report and Lean agree on the decisive statement, and the report makes no stronger claim than the formalized result.

## Disposition

APPROVED — merged as PR 1258. The submission gives a complete, formalised disproof of conjecture 00000001052.
