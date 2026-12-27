# Guide to the proof

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Original problem record](../euclidean/target.json) · [Version history](../README.md#version-history)

## The Euclidean question

The target is the first assertion of [Theorem 1.1](paper.tex#L94) at $d=3$. For **every** pair of bounded Borel sets $A,B\subseteq\mathbb R^3$ with nonempty interior and equal Lebesgue measure, produce a finite Borel partition of $A$ and orientation-preserving rigid motions whose images partition $B$ exactly. The partitions are pointwise, including the null sets. The motions have the form $x\mapsto Ux+b$ with $U\in\mathrm{SO}(3)$.

See [Marks, §4, after Theorem 4.1](https://math.berkeley.edu/~marks/papers/measurable_graph_comb.pdf#page=10) and [Grabowski, Máthé and Pikhurko (GMP), §9](https://arxiv.org/pdf/1601.02958v6#page=51). The second assertion of Theorem 1.1 gives a common list of motions when outer and inner radii are fixed. It is stronger than the original question.

The [first unified version](https://github.com/VictorLiwentao/borel-equidecomposition/blob/a704dc3352a4070ec8475e6bebad913f87921790/paper/paper.pdf#page=2) called this Corollary 1.1. The statement now opens the paper as Theorem 1.1. The LaTeX label `euclidean` and the mathematical target are unchanged. The current [proof outline](paper.pdf#page=3) and [two-centre diagram](paper.pdf#page=11) explain the two main reductions.

## Proof dependencies in Sections 1–4

| Step | Result | Key point to check |
|---|---|---|
| Obtain a matching off a null set | [GMP, Theorem 1.2](https://arxiv.org/pdf/1601.02958v6#page=2) | Restrict each measurable piece to a conull Borel subset. For the uniform list use §2.2 instead. |
| Displace singular probabilities | [Proposition 4.1](paper.tex#L738) | The angular spectral gap and three successive averages give a uniform gap in total variation. The Euclidean argument uses $r=1/2$. |
| Produce a pointwise flow | [Lemma 3.1](paper.tex#L513) | Select a whole continuous field at each threshold. Control the thresholds on which the neighbouring selections differ. The divergence bound holds at **every** exceptional point in the compact region. |
| Compress labelled copies | [Lemma 3.2](paper.tex#L646) | The region contains all paths of length at most $kC$. Retain generator and unit indices for coincident endpoints and loops. |
| Fold the output cubes | [Lemma 4.2](paper.tex#L903) | Keep the half-open cube index as an extra label. The number of cubes grows polynomially in $k$ while the input label count grows exponentially. |
| Absorb the exceptional set | [Lemma 2.1](paper.tex#L285), proved for Euclidean space in §4.2 | Choose the finite list before the invariant Borel null set. Scaling conjugates the motions and never acts on a piece by itself. |
| Repair the matching | [Proposition 2.3](paper.tex#L320) | Saturate both defects under one countable group. Two Borel injections and Schröder–Bernstein give a bijection on the enlarged defects with a finite list of motions. |

The [Lean proof](../BorelEquidecomposition/AllDimensions.lean#L52) establishes both conclusions for every $d\ge3$. It proves the [spherical spectral gap](../SPECTRAL-GAP.md) and supplies its own matching argument. [Section 8](paper.pdf#page=20) explains how the formal proof handles dimension induction, matching and the passage from labels to pieces. The [verification guide](../VERIFICATION.md) links these steps to Lean. For the original three-dimensional question see the [statement with the pieces written out](../BorelEquidecomposition/Explicit.lean#L49).

## The general results

[Theorem A](paper.tex#L169) concerns the class of sets with compact closure for which a finite union of translates contains a nonempty open set. [Theorem B](paper.tex#L190) fixes a compact region and a common finite covering family, then chooses the list of motions **before** the input sets.

- [Section 5](paper.tex#L990) replaces Euclidean grid folding by a packing estimate. It handles spheres and hyperbolic spaces in dimensions at least three using Proposition 4.1.
- [Section 6](paper.tex#L1077) supplies the small motions needed on the two-sphere, the hyperbolic plane and the punctured plane. The last action uses linear maps in $\mathrm{SL}_2(\mathbb R)$ and compact closure in the punctured space.
- [Section 7](paper.tex#L1435) uses an affine action on the torus. On the plane the allowed maps have integer linear part of determinant one and arbitrary real translation.

## Reproducible checks

From the repository root run `python3 verify_papers.py`. The source is self-contained and uses pdfLaTeX with TikZ and needspace. The [grid checks](check.py) test the half-open convention on 10,125 rational points and the label counts in 48 examples. The [earlier checks](../five-actions/check.py) cover local label assignments, two matrix constructions and the exponent inequality in the counting argument. These are finite tests. They do not verify the infinite-space arguments or constitute a Lean proof.
