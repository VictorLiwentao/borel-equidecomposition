# Borel equidecomposition and the absorption of null sets

**Wentao Li** · First draft December 25, 2026 · Revised December 27, 2026

[**Paper**](paper/paper.pdf) · [**Lean proof**](BorelEquidecomposition/AllDimensions.lean#L52) · [Verification guide](VERIFICATION.md) · [LaTeX](paper/paper.tex) · [BibTeX](citation.bib) · [Version history](#version-history)

**Theorem 1.1 · Verified in Lean 4.** Let $A$ and $B$ be bounded Borel sets in $\mathbb{R}^d$ with $d\ge 3$, nonempty interiors and equal volume. There is a finite partition of $A$ into Borel pieces that can be rotated and translated to form a partition of $B$. Both partitions cover every point, even when the boundaries have positive volume.

The [original question in three dimensions](BorelEquidecomposition/Explicit.lean#L49) is stated entirely in Mathlib terms. The [general theorem](BorelEquidecomposition/AllDimensions.lean#L52) also gives a uniform choice of motions. If both sets lie in a ball of radius $R$ and each contains a ball of radius $\rho>0$, one finite list of motions works for every such pair. The list depends only on $d,R,\rho$.

## Results

| Paper | Statement | Verified in Lean |
|---|---|---|
| [Theorem 1.1](paper/paper.tex#L94) | Exact Borel equidecomposition and the common finite list of motions | [Both parts, all $d\ge 3$](BorelEquidecomposition/AllDimensions.lean#L52) |
| [Theorem A](paper/paper.tex#L169) | Classification for sets with compact closure and finitely many translates covering a nonempty open set | [Euclidean case](BorelEquidecomposition/AllDimensions.lean#L45) |
| [Theorem B](paper/paper.tex#L190) | One finite list of motions under common covering bounds | [Euclidean case](BorelEquidecomposition/AllDimensions.lean#L41) |

The paper treats [five geometric actions](https://arxiv.org/pdf/1601.02958v6#page=51). The sphere, affine plane, punctured plane and hyperbolic space remain outside the formalization. The affine plane allows integer linear maps of determinant one and translations. The question for planar rigid motions alone lies outside these results.

## Proof idea

A [matching](BorelEquidecomposition/Matching.lean#L21) that works almost everywhere can leave uncountably many points on one side and none on the other. The [opening example](paper/paper.pdf#page=2) shows how three translations repair one such matching.

In general, the proof enlarges both exceptional sets using the same countable group of motions. It [compresses labelled copies](BorelEquidecomposition/Compression.lean#L389) of the resulting null set to build injections in both directions. A [Borel Schröder–Bernstein argument](BorelEquidecomposition/Bernstein.lean#L17) then gives a bijection using only finitely many motions.

The formal proof derives [displacement and expansion in three dimensions](BorelEquidecomposition/SpectralGap.lean#L27) from a [spectral gap on the two-sphere](SPECTRAL-GAP.md), then [lifts both estimates by induction](BorelEquidecomposition/AllDimensions.lean#L20). The [proof guide](paper/README.md) maps the argument to the manuscript.

## Verification

[Verified commit `c8603ea`](https://github.com/VictorLiwentao/borel-equidecomposition/commit/c8603ea9315d59c14f3032aec49876f862b501d5) · [Lean 4.35.0](lean-toolchain) · [Pinned Mathlib](lake-manifest.json)

| Check | Recorded result |
|---|---|
| [Lean kernel replay](verification/replay.log) | All 82 project modules |
| [Axiom audit](verification/audit.log) | 83 declarations, each depending only on `propext`, `Classical.choice` and `Quot.sound` |
| [Nanoda](verification/nanoda.log) | 56,977 declarations checked without errors, including dependencies |

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
bash verify.sh
```

For the additional Nanoda check, run `bash verify.sh --nanoda` with `leanexport` and `nanoda_bin` available. See the [verification guide](VERIFICATION.md#reproduce-the-checks) for details.

[Challenge.lean](Challenge.lean) states the four Euclidean results using only Mathlib. [Solution.lean](Solution.lean) proves these statements from the library, and [formalization.yaml](formalization.yaml) records the scope, sources and authorship. See [Compare the statements](VERIFICATION.md#compare-the-statements).

The separate [manuscript checks](paper/README.md#reproducible-checks) run with `python3 verify_papers.py`. They verify checksums, test the finite examples and rebuild the three PDFs. Use `--no-tex` to skip compilation.

## Version history

| Date | Version | Files |
|---|---|---|
| Dec 27, 2026 | **Hexagon edition** · [Section 8](paper/paper.pdf#page=20) traces the Euclidean proof in Lean | [PDF](paper/paper.pdf) · [LaTeX](paper/paper.tex) |
| Dec 26, 2026 | Lean verification of the Euclidean results | [Proof](https://github.com/VictorLiwentao/borel-equidecomposition/tree/c8603ea9315d59c14f3032aec49876f862b501d5) · [Verification](VERIFICATION.md) |
| Dec 26, 2026 | Revised unified paper with the two-centre argument | [PDF](https://github.com/VictorLiwentao/borel-equidecomposition/blob/5870ea0c92bf1759ce175ba7f1306ac0f5af0fc3/paper/paper.pdf) · [LaTeX](https://github.com/VictorLiwentao/borel-equidecomposition/blob/5870ea0c92bf1759ce175ba7f1306ac0f5af0fc3/paper/paper.tex) |
| Dec 26, 2026 | First unified manuscript | [PDF](https://github.com/VictorLiwentao/borel-equidecomposition/blob/a704dc3352a4070ec8475e6bebad913f87921790/paper/paper.pdf) · [Source](https://github.com/VictorLiwentao/borel-equidecomposition/blob/a704dc3352a4070ec8475e6bebad913f87921790/paper/paper.tex) |
| Dec 26, 2026 | Five geometric actions | [PDF](five-actions/paper.pdf) · [Source](five-actions/paper.tex) · [Checks](five-actions/CHECKS.md) |
| Dec 25, 2026 | Original Euclidean argument | [PDF](euclidean/paper.pdf) · [Source](euclidean/paper.tex) · [Notes](euclidean/README.md) |

The earlier Euclidean and five-action drafts are preserved in the [original release](https://github.com/VictorLiwentao/borel-equidecomposition/tree/e58cc40e4c2999b66c08a79f0fc161db3cf1db31). The first research folders remain available in the math repository for the [Euclidean](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-equidecomposition) and [five-action](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-five-actions) drafts.

## Contributions

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the arguments and prepared the manuscript. OpenAI coding agents formalized the Euclidean results in Lean. `Challenge.lean`, `Solution.lean` and the metadata were written with Claude Code. OpenAI Codex helped revise the Hexagon edition.

[Original problem record](euclidean/target.json) · [Research catalogue](https://github.com/VictorLiwentao/math) · [Apache 2.0](LICENSE)
