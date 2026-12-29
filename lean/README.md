<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All three main results are proved, given the quantitative isoperimetric inequality of Fusco, Maggi and Pratelli and the tangent half-space and density theorem of De Giorgi. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms have the stated types. | Passed |
| nanoda | An independent kernel checks the exported proofs of the three main results. | Passed |
| Comparator | The three proved theorems match their Lean statements in DropChallenge.lean. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-one-nearly-round-drop/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop/tree/main/lean

# One nearly round drop in the Hubbard model

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hubbard-model-one-nearly-round-drop).

The proof library uses Lean’s three standard axioms. Fifteen of the 22 numbered results require no further inputs. Seven and the diameter supplement take both geometric results below as explicit hypotheses. These outside results are not proved here. Lemma 2.3 uses the constructed family, Proposition 3.4 uses a finite spin-label distribution, and Lemma 5.1 uses selected windows. For Proposition 5.2 the proof also gives a construction depending only on the leaf and cut.

The comparison concerns the square and simple cubic lattices. Write d for the dimension, L for the torus side, U for the repulsion and h for the number of missing electrons. Thus h ≤ L^d. Write R = (U/4)^(1/(d+2)). Given the accuracy, the two main theorems take U and h sufficiently large and L a power of two at least four with L ≥ C h^(1/d) R. The threshold on U is independent of h and L.

* Theorem 1.1 follows from the upper bound in Theorem 2.1 and the lower bound in Theorem 5.4. The proof chooses common thresholds for both bounds. The joined state in Lemma 2.4 supplies the upper bound. The lower bound is proved assuming the two published geometry results below.
* Theorem 1.2 follows from the pure-state assertion of Theorem 5.6. A spectral decomposition and two-vector superpositions give the same probability bound for mixed states with the same energy allowance. For 0 < ζ ≤ 1 this requires (L/R)^d ≤ h^(1+1/(4d)). The permitted excess above the sector minimum is ε h^(1−1/d)/R², with ε > 0 chosen for the accuracy. On each prescribed division the signed charge fits one ball simultaneously in all cubes with probability at least 1 − ζ.
* Corollary 1.3 follows from Theorem 1.2 along growing dyadic tori at sufficiently large fixed U with limiting density 0 < δ ≤ c U^(−d/(d+2)). The proof establishes both size restrictions, the eventual ground-state conclusion and the positive limiting ratio of diameter to torus side. The additional theorem `corollary_1_3_diameter` eventually identifies the Euclidean quotient diameter uniformly over all centers.
* Theorem 2.1 follows from Lemma 2.4 and positivity of the continuum surface term. Both ingredients are proved without the geometric hypotheses. The deduction includes charge selection, disjoint placement, filling the residual charge and the neutral surroundings for sufficiently large U and h under the same lower size bound, allowing every side divisible by four.
* Lemma 2.2 is proved. The continuum states on grid covers have smooth kernels, a smooth spin line near the cover and the exact Fermi sea in the deep interior. The derivative and perimeter bounds use constants chosen before dilation.
* Lemma 2.3 is proved. The family constructed for Lemma 2.2 serves every positive dipole tolerance. The lattice state has the exact local moments of the polarized sea in the deep interior, no holes near the outer boundary, and uniform estimates for all unions of unit grid cells.
* Lemma 2.4 is proved. The trial is a mixture of joined states on one region. The same mixture bounds the energy and the mean absolute charge deviation.
* Lemma 2.5 holds for sufficiently large U after fixing the dimension, grid side and area constant. It covers every allowed region and signed charge. The statement gives a vanishing error coefficient. The proof chooses a constant divided by the polaron radius.
* Lemma 2.6 covers all physical signed sectors for large U, sides divisible by four and L/R ≥ 1. A separate half-filling estimate also covers shorter sides.
* Lemma 2.7 uses the lower bound in Lemma 2.6. Both parts use the standing assumptions of the finite-torus subsection, with large U, L divisible by four and L/R ≥ 1. The argument controls the mean charge crossing a cut and the mean effect of defect removal over common shifts. Both sides of a cut and a simultaneous box division are included.
* Lemma 3.1 is proved. The uniform thresholds cover pressure and density at both shifts and the translated cell measurements at the first shift.
* Proposition 3.2 is proved. Both dimensions use the pressure of an actual finite reference state. The error from opening the periodic lattice is bounded by a constant times the number of holes divided by the rescaled side.
* Proposition 3.3 is proved using Proposition 3.2 and Lemma 2.6. Signed-sector admissibility and the gain for sufficiently dilute positive hole counts use a common stopping threshold for all admissible rounded base widths.
* The finite-law version of Proposition 3.4 is proved for one pair family on a finite sample of actual spin labels. The same law gives the energy comparison at the variable coefficient, the mean area and conditional mean trace bounds, the periodic sea identity on positive outcomes and the probability estimate.
* Proposition 4.1 is proved. In the deep interior the pointwise density and the compressed quadratic form agree exactly with the sea. The energy error uses shallow and transition volumes and the positive part of the transfer energy.
* Lemma 4.2 is proved for complex Hilbert spaces by projecting onto balls of variable radius and estimating differences. For t > 0 the Fourier transform vanishes almost everywhere above angular frequency 2/t.
* Lemma 5.1 is proved. For each selected dyadic window whose first lattice scale tends to infinity, the estimate holds for sufficiently large R and L/R on dyadic tori with L ≥ 4, α₀ ≤ α′ < α_d and bond parameter 0 < δ < 1/8. The comparison constant depends only on d. The density limit in Proposition 4.1 holds for every admissible scale choice.
* Proposition 5.2 is proved using the finite distribution from Proposition 3.4 and the continuum transfer. The trace and the symmetric difference of the occupied and full regions are controlled on the same event. In `proposition_5_2_leaf_cut` both the state and the event depend only on the leaf and the independent cut, so the same bounds hold on any extension with this marginal.
* Lemma 5.3 uses the earlier integer-trace proof with the two geometric hypotheses in `OneDrop/FromG.lean`. Theorem 5.4 follows under the same two hypotheses via Proposition 5.2 and the trace lower bound.
* Proposition 5.5 follows from quantitative isoperimetry and the theorem of De Giorgi via the earlier continuum estimates in `OneDrop/FromG.lean`. It allows fractional occupations in admissible large-trace near-minimizers. The proof rounds the retained trace for spatial and surface-energy scaling.
* Theorem 5.6 follows from the upper bound, admissibility, the joint continuum states, stability, and the continuum energy estimates. This includes the simultaneous charge bound and the return to the original state.

The [claim map](CLAIM_MAP.tsv) summarizes the scope of each proof. The three main results in [RegistrySolution.lean](RegistrySolution.lean) and the four results from Lemma 5.3 through Theorem 5.6 assume both of the following results in dimension d. The diameter supplement uses both as well.

* Quantitative isoperimetry of Fusco, Maggi and Pratelli compares a measurable set of finite perimeter to an equal-volume ball of positive radius.
* De Giorgi’s theorem supplies the tangent half-space and cube perimeter density at almost every point for the perimeter measure of an eligible profile.

The [proof guide](WHAT_TO_READ.md) identifies the hypotheses in both forms of the statements. For sufficiently large U the right derivative in the energy formula agrees with the initial linear slope, using the earlier zero-doping proof included here.

[Proof guide](WHAT_TO_READ.md) · [Main comparison statements](DropChallenge.lean)

## How to verify

Install Lean through elan, Git and Python 3.11 or later. From this directory run the following command.

```sh
./scripts/check.sh
```

The script verifies the locked files, scans the sources, builds the solution and the separate comparison problem, then checks the axioms of the 22 mapped declarations and four supporting results. The latter cover the energy coefficients, existence of physical examples for every accuracy, the Euclidean quotient diameter and the leaf and cut construction. The three open bodies in `DropChallenge.lean` are the comparison problems. The solution does not import that file.

A successful run ends with `PASS Build, source scan and solution axiom checks.` The project includes several thousand source modules. Some modules used over 7 GiB in individual replay. Allow room for several modules in parallel and additional space for the comparator export.

For a separate check of the three main theorem types and their foundational dependencies, run the following after the build.

```sh
lake env lean PrintAxioms.lean
```

To include the standard Lake comparison, use `./scripts/check.sh --compare`.

Copyright (C) Dave Goel 2026–now. All rights reserved. This reservation applies to new work and documentation. Earlier grants remain in force, including Apache-2.0 for files and portions from revisions 595efa3b, 11fdc534 and 352255de and the credited third-party material. See LICENSE and NOTICE.
