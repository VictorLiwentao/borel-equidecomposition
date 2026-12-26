# Borel equidecomposition and the absorption of null sets

**Wentao Li and ChatGPT (OpenAI)** · First draft December 25, 2026 · Revised December 26, 2026

[**Read the paper**](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof guide](paper/README.md) · [BibTeX](citation.bib) · [Earlier drafts](#version-history)

Two bounded Borel sets of equal volume in Euclidean dimension $d\ge3$ are equidecomposable by finitely many rotations and translations if both sets have nonempty interior. The proposed proof gives Borel pieces covering every point, even when the boundaries have positive volume.

The main difficulty is that an almost-everywhere matching can leave uncountably many points on one side and none on the other. The [opening example](paper/paper.pdf#page=1) shows how three translations repair one such matching. Sections 2–4 give the proof for general sets satisfying the hypotheses of Theorem 1.1.

## Results

| Statement | Scope |
|---|---|
| **Theorem 1.1** | The Euclidean question, including dimension three. Sections 1–4 give the full argument for this case. |
| **Theorem A** | A classification for all five actions in [Grabowski, Máthé and Pikhurko, Example 1.9 and §9](https://arxiv.org/pdf/1601.02958v6#page=51). The sets have compact closure and finitely many translates cover a nonempty open set. |
| **Theorem B** | Under common covering bounds, one finite list of motions works for all eligible pairs. The Borel pieces may depend on the pair. |

The five settings are Euclidean space, the sphere, the affine plane, the punctured plane and hyperbolic space. The affine plane allows integer linear maps of determinant one and translations. The question for planar rigid motions alone lies outside these results.

## Proof idea

A measurable matching leaves two null sets that can have different cardinalities. The proof enlarges both exceptional sets using the same countable group of motions. It then compresses labelled copies of the resulting null set and places the remaining copies in disjoint regions. This produces injections in both directions. A Borel Schröder–Bernstein argument finishes the matching using finitely many motions.

## Verification

**Lean 4 formalization in progress.** The [three-dimensional statement](BorelEquidecomposition/Bridges.lean#L30) still requires two analytic inputs. The [measurable matching proof](BorelEquidecomposition/Matching.lean#L21) and the [repair of null sets](BorelEquidecomposition/Repair.lean#L123) are formalized. See the [verification guide](VERIFICATION.md) for the exact scope and [Lean's output](verification/audit.log#L74) for the hypotheses.

```sh
lake exe cache get
bash verify.sh
```

The [paper guide](paper/README.md) describes the separate manuscript and finite example checks.

```sh
python3 verify_papers.py
```

With Python 3.10+ and pdfLaTeX (including TikZ and needspace), this checks file hashes, runs the finite tests and rebuilds the current PDF and both original drafts in temporary directories. Use `--no-tex` to skip compilation.

## Version history

| Date | Version | Files |
|---|---|---|
| Dec 26, 2026 | **Revised unified paper** · preferred citation | [PDF](paper/paper.pdf) · [Source](paper/paper.tex) |
| Dec 26, 2026 | First unified manuscript | [PDF](https://github.com/VictorLiwentao/borel-equidecomposition/blob/a704dc3352a4070ec8475e6bebad913f87921790/paper/paper.pdf) · [Source](https://github.com/VictorLiwentao/borel-equidecomposition/blob/a704dc3352a4070ec8475e6bebad913f87921790/paper/paper.tex) |
| Dec 26, 2026 | Five geometric actions | [PDF](five-actions/paper.pdf) · [Source](five-actions/paper.tex) · [Checks](five-actions/CHECKS.md) |
| Dec 25, 2026 | Original Euclidean argument | [PDF](euclidean/paper.pdf) · [Source](euclidean/paper.tex) · [Notes](euclidean/README.md) |

The earlier Euclidean and five-action drafts are preserved in the [original release](https://github.com/VictorLiwentao/borel-equidecomposition/tree/e58cc40e4c2999b66c08a79f0fc161db3cf1db31). The first research folders remain available in the math repository for the [Euclidean](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-equidecomposition) and [five-action](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-five-actions) drafts.

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the arguments and prepared the manuscript.

[Original problem record](euclidean/target.json) · [Research catalogue](https://github.com/VictorLiwentao/math) · [Apache 2.0](LICENSE)
