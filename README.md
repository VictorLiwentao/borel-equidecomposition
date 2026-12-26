# Borel equidecomposition and the absorption of null sets

**Wentao Li and ChatGPT (OpenAI)** · First draft December 25, 2026 · Revised December 26, 2026

[**Read the paper**](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof guide](paper/README.md) · [BibTeX](citation.bib) · [Earlier drafts](#version-history)

**Can you cut a ball into finitely many Borel pieces and reassemble them into a cube of the same volume using only rotations and translations?**

The paper gives a proposed affirmative answer for any two bounded Borel sets of equal volume with nonempty interior in Euclidean dimension $d\ge 3$. The pieces cover every point of each set.

## Results

| Statement | Scope |
|---|---|
| **Corollary 1.1** | The Euclidean question, including dimension three. Sections 1–4 give the full argument for this case. |
| **Theorem A** | A classification for all five actions in [Grabowski, Máthé and Pikhurko, Example 1.9 and §9](https://arxiv.org/pdf/1601.02958v6#page=51). The sets have compact closure and finitely many translates cover a nonempty open set. |
| **Theorem B** | Under common covering bounds, one finite list of motions works for all eligible pairs. The Borel pieces may depend on the pair. |

The five settings are Euclidean space, the sphere, the affine plane, the punctured plane and hyperbolic space. The affine plane allows integer linear maps of determinant one and translations. The question for planar rigid motions alone lies outside these results.

## Proof idea

A measurable matching leaves two null sets that can have different cardinalities. The proof enlarges both exceptional sets using the same countable group of motions. It then compresses labelled copies of the resulting null set and places the remaining copies in disjoint regions. This produces injections in both directions. A Borel Schröder–Bernstein argument finishes the matching using finitely many motions.

## Verification

The manuscript contains written proofs. No Lean verification is claimed. The [proof guide](paper/README.md) separates the Euclidean argument from the extensions and lists the steps checked by finite examples.

```sh
python3 verify_papers.py
```

With Python 3.10+ and pdfLaTeX, this checks file hashes, runs the finite tests and rebuilds all three PDFs in temporary directories. Use `--no-tex` to skip compilation.

## Version history

| Date | Version | Files |
|---|---|---|
| Dec 26, 2026 | **Unified manuscript** · preferred citation | [PDF](paper/paper.pdf) · [Source](paper/paper.tex) |
| Dec 26, 2026 | Five geometric actions | [PDF](five-actions/paper.pdf) · [Source](five-actions/paper.tex) · [Checks](five-actions/CHECKS.md) |
| Dec 25, 2026 | Original Euclidean argument | [PDF](euclidean/paper.pdf) · [Source](euclidean/paper.tex) · [Notes](euclidean/README.md) |

Both earlier drafts are preserved in the [original release](https://github.com/VictorLiwentao/borel-equidecomposition/tree/e58cc40e4c2999b66c08a79f0fc161db3cf1db31). The first research folders remain available in the math repository for the [Euclidean](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-equidecomposition) and [five-action](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-five-actions) drafts.

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the arguments and prepared the manuscript.

[Original problem record](euclidean/target.json) · [Research catalogue](https://github.com/VictorLiwentao/math) · [Apache 2.0](LICENSE)
