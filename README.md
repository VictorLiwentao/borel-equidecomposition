# Borel equidecomposition

**Wentao Li and ChatGPT (OpenAI)** · December 25–26, 2026

[Euclidean paper](euclidean/paper.pdf) · [Five geometric actions](five-actions/paper.pdf) · [Proof checks](five-actions/CHECKS.md) · [BibTeX](citation.bib)

**Can two bounded Borel sets in three-dimensional space with equal volume and nonempty interior be cut into finitely many matching Borel pieces?**

The first manuscript proposes an affirmative answer in every Euclidean dimension $d\ge 3$. Each piece moves by an orientation-preserving isometry. The second manuscript extends the argument to all five settings of [Grabowski, Máthé and Pikhurko, Example 1.9 and §9](https://arxiv.org/pdf/1601.02958v6#page=51).

| Manuscript | Scope | Files |
|---|---|---|
| December 25 · Euclidean spaces | The original three-dimensional question and all higher dimensions | [PDF](euclidean/paper.pdf) · [Source](euclidean/paper.tex) · [Proof guide](euclidean/README.md) |
| December 26 · Five geometric actions | Euclidean, spherical, affine planar, punctured planar and hyperbolic settings | [PDF](five-actions/paper.pdf) · [Source](five-actions/paper.tex) · [Allowed maps](five-actions/README.md) |

## The proof idea

A measurable equidecomposition gives a Borel matching away from two sets of measure zero. Those exceptional sets can still be uncountable. The main step is to absorb them using finitely many motions while keeping each piece Borel. A Borel Schröder–Bernstein argument then gives an exact matching, including every exceptional point.

The planar case in the second manuscript permits translations and integer linear maps of determinant one. It does not establish equidecomposition by planar rigid motions alone.

## Verification

Both manuscripts are proposed written proofs. Neither has been formalized in Lean. The [Python checks](five-actions/check.py) cover finite label assignments, matrix identities and inequalities used in the construction. The analytic arguments and the passage to all Borel sets are in the manuscripts.

```sh
python3 verify_papers.py
```

With Python 3.10+ and pdfLaTeX this checks the file hashes, runs the finite tests and rebuilds both PDFs in temporary directories. Pass `--no-tex` to skip compilation.

## Citation and provenance

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the arguments and manuscripts. Cite the paper covering the action you use. The original files remain in the [Euclidean](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-equidecomposition) and [five-action](https://github.com/VictorLiwentao/math/tree/3014660faffd5ef26af34408e6f96e67d16ed330/docs/research-notes/borel-five-actions) research folders.

[Original problem record](euclidean/target.json) · [Research catalogue](https://github.com/VictorLiwentao/math) · [Apache 2.0](LICENSE)
