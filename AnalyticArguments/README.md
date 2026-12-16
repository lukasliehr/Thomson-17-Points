# Analytic arguments

[Read the paper](analytic_arguments.pdf) · [View the LaTeX source](analytic_arguments.tex) · [Find the certificates](../Certificates/README.md)

Theorem 1.1 states the solution of the Thomson problem for 17 points, including uniqueness, the height and energy enclosures, the symmetry group and the convex hull. The statements headed **Certificate** specify the finite claims on which the proof depends. The [certificate index](../Certificates/README.md#certificate-index) connects their numbers to the data and the corresponding programs.

## Guide to the proof

| Sections | Argument |
| --- | --- |
| 1–2 | The exact one-parameter family, strict convexity in the squared height and stationarity with respect to unrestricted variations |
| 3 | Orthogonal alignment, a uniform local lower bound for the energy and the estimate identifying the localized minimizer |
| 4 | Positive kernels on pairs and triples, force identities and verification of polynomial lower bounds |
| 5–6 | Separation, exclusion of crossings, bounds on the degrees and two counting inequalities that rule out pentagonal faces |
| 7–8 | Connectivity, common neighbours and the two anchored energy comparisons |
| 9–11 | Coverage by octahedral splits and reverse deletions, three shared inequalities, rank three and the labelled energy comparisons reducing the list to 33 graphs |
| 12–13 | The 40 common edges, labelling by a largest diagonal and the angle inequalities at a vertex of degree six |
| 14 | A single stationary comparison for all 33 records through a diagonal limit of 0.40 and the separate coordinate-box estimate |
| 15 | Exclusion of the upper bands and the remaining marked and grouped cases, completing the proof of global optimality and uniqueness |
| 16–17 | Symmetries, the supporting faces of the convex hull and the accounting of the finite checks |

The graph used to prove optimality has **40** edges at the solution. The convex hull has **45**. Its five additional edges join consecutive points of the equatorial pentagon.

## Building the paper

The source is self-contained. Run the following in this directory with a TeX Live installation providing AMS-LaTeX, Latin Modern, mathtools, booktabs, microtype, hyperref and xurl.

```sh
pdflatex -halt-on-error -no-shell-escape analytic_arguments.tex
pdflatex -halt-on-error -no-shell-escape analytic_arguments.tex
```

The second pass resolves the internal references. [Replaying the certificates](../Certificates/README.md#verification) is a separate computation.
