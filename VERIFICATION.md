# Borel equidecomposition in Lean 4

**Theorem 1.1 remains conditional in Lean.** The [three-dimensional statement](BorelEquidecomposition/Bridges.lean#L30) and the [printed signature](verification/audit.log#L74) show exactly where the proof starts. Two analytic inputs remain. The proof of measurable matching is included in the project.

[Paper](paper/paper.pdf) · [Lean library](BorelEquidecomposition.lean) · [Audit](Audit.lean) · [Reproduction](#reproduce-the-checks)

## The statement

The space is `EuclideanSpace ℝ (Fin d)` with Borel sets and Lebesgue volume. Each member of [`Direct d`](BorelEquidecomposition/Euclidean.lean#L27) is an affine isometry whose linear part has determinant one. Translations are included. A [`Partition W A B`](BorelEquidecomposition/Partition.lean#L17) gives measurable pieces indexed by a finite set of motions. Their pairwise disjoint union is exactly $A$. Their images under the indicated motions are pairwise disjoint and have union exactly $B$. Both equalities include every exceptional point.

[`Euclidean.three`](BorelEquidecomposition/Bridges.lean#L30) assumes the following facts about the action on $\mathbb R^3$ before either input set is specified.

1. **Displacement of singular probabilities.** [`FixedGap`](BorelEquidecomposition/Scale.lean#L19) asks for a nonempty finite set $S$ and a single $\eta>0$ such that each Borel probability $\nu$ singular to volume has $\|\nu-s_*\nu\|_{\rm TV}\ge\eta$ for some $s\in S$. The norm is the mass of the total variation measure, with maximum distance two. See K. Slutsky, [*The Borel Ruziewicz problem*, Proposition 6.9 and Theorem 5.8](https://arxiv.org/pdf/2611.24066v1). The formal [two-centre argument](BorelEquidecomposition/ThresholdCentres.lean#L328) gives [this implication](BorelEquidecomposition/Bridges.lean#L11) from [explicit geometric data](BorelEquidecomposition/ThresholdCentres.lean#L297). Constructing those data still requires the angular estimate from the spherical spectral gap, avoidance of exceptional points and the radial and polar measure laws.
2. **Expansion on one compact region.** For one compact $P$ with nonempty interior, [`DomainExpansion`](BorelEquidecomposition/Expansion.lean#L54) requires that for every $0<\theta<1$ some finite $R$ works for every Borel $E\subseteq P$, giving $|P\cap RE|\ge\min((1-\theta)|P|,|E|/\theta)$. See Ł. Grabowski, A. Máthé and O. Pikhurko, [*Measurable equidecompositions for group actions with an expansion property*, Example 1.9(i) and Theorem 1.11](https://arxiv.org/pdf/1601.02958v6#page=7). Lean proves [transfer to all compact regions with interior](BorelEquidecomposition/Expansion.lean#L613). The [overlap criterion](BorelEquidecomposition/Expansion.lean#L564) gives another route. Its geometric lower bound and angular error estimate still need a concrete proof on a region such as an annulus.

These are references to the mathematical literature. Neither fact is declared as an axiom. The two hypotheses are visible in the theorem type, so even a successful kernel replay of this project leaves them to be proved.

## Measurable matching

[`matchingPrinciple`](BorelEquidecomposition/Matching.lean#L21) proves the matching result needed in §2 for a finite symmetric family of measurable, measure-preserving motions. It applies on a measurable space with measurable equality. The two sides must be measurable with equal positive finite measure. On either side, the neighbours of each measurable subset must have at least twice its measure or more than half the opposite side's measure. The conclusion gives a Borel bijection on conull subsets in the Euclidean case.

The manuscript invokes a matching theorem. The Lean proof supplies a direct argument for these particular graphs. Compare [Grabowski, Máthé and Pikhurko, Theorem 3.3](https://arxiv.org/pdf/1601.02958v6) and [Lyons and Nazarov, Remark 2.6](https://arxiv.org/pdf/0911.0092v3).

* [Alternating growth](BorelEquidecomposition/MatchGrowth.lean#L66). Start with the unmatched source points of a partial matching. Alternate all permitted forward edges with matched edges traversed backwards. If the first $2k$ target layers meet the unmatched target in measure zero, the unmatched source mass $u$ satisfies $2^k u\le |A|$. Forward expansion controls the layers below half volume. Reverse expansion controls the complements above half volume.
* [Rerouting](BorelEquidecomposition/Augment.lean#L52). In the first target layer of positive unmatched mass, select a positive-measure family of paths by tracing finitely many motions backwards. Each step stays in the new part of its layer, keeping the sources and targets on different levels disjoint. If the first such layer is $n+1$, a gain of mass $\delta$ changes the matching on mass at most $(n+1)\delta$.
* [A bound on all future changes](BorelEquidecomposition/MatchStep.lean#L25). The growth estimate implies that this edit costs at most the drop in $100\sqrt{|A|}\sqrt{u}$. These drops telescope. The [limit argument](BorelEquidecomposition/MatchLimit.lean#L129) removes a measurable null set and takes the eventual pointwise value of the matching everywhere else.
* [Minimality](BorelEquidecomposition/MatchEnd.lean#L61). Choose successive matchings approaching the infimum of the losses attainable from each stage under that cost bound. Their limit permits no further such improvement. Any positive loss would allow one more rerouting, so the loss is zero. Preservation of volume then makes the range conull as well.

## From the conull matching to a partition

| Manuscript | Formal result | Scope |
|---|---|---|
| §2 | [Uniform expansion](BorelEquidecomposition/Expansion.lean#L81) and [matching](BorelEquidecomposition/Matching.lean#L21) | A common finite cover and expansion give a finite list of motions for conull matching. |
| §3, Lemma 3.1 | [TV witnesses](BorelEquidecomposition/Separation.lean#L327), [separation](BorelEquidecomposition/Separation.lean#L194), [threshold selection](BorelEquidecomposition/Threshold.lean#L554) | From displacement, continuous tests and separation give local fields. A common threshold produces a Borel field with pointwise divergence control. |
| §3, Lemma 3.2 | [Integer compression](BorelEquidecomposition/Compression.lean#L389) | Rounding, finite labels and iteration give an injection with bounded word length. |
| §4 | [Scaling](BorelEquidecomposition/Scale.lean#L63), [covering](BorelEquidecomposition/Balls.lean#L142), [folding](BorelEquidecomposition/Folding.lean#L205), [absorption](BorelEquidecomposition/Absorption.lean#L57) | Conjugating by dilations preserves the allowed motions. The formal proof uses overlapping balls in place of half-open cubes and retains a chosen ball index in the label. |
| §2, Proposition 2.3 | [Repair](BorelEquidecomposition/Repair.lean#L123), [Schröder–Bernstein](BorelEquidecomposition/Bernstein.lean#L17), [pieces](BorelEquidecomposition/Partition.lean#L23) | Saturate both exceptional sets and build two injections, then a pointwise bijection and a disjoint partition. |
| §1 | [Necessity](BorelEquidecomposition/Classification.lean#L39), [classification](BorelEquidecomposition/Reduction.lean#L28), [uniformity](BorelEquidecomposition/Reduction.lean#L38) | Necessity is proved without the analytic inputs. For the conditional Euclidean converse the common finite list for fixed radii is chosen before $A,B$. |
| §5 | [Local packing](BorelEquidecomposition/LocalPacking.lean#L41) | Abstract single-scale criterion. The applications to the other actions in §§5–7 are incomplete. |

There is also a [shorter route](BorelEquidecomposition/Upgrade.lean#L49) to a nonuniform partition. Given the displacement gap, a partition measurable for the completion is equivalent to a Borel one for the Euclidean domains. [Restriction to conull Borel pieces](BorelEquidecomposition/Completion.lean#L126) supplies the matching. This route takes a completed-measure partition as input. Its existence for equal-volume sets is the content of [Grabowski, Máthé and Pikhurko, Theorem 1.2](https://arxiv.org/pdf/1601.02958v6#page=2) in this case.

## Reproduce the checks

Install Lean through elan. The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake manifest](lake-manifest.json) pins Mathlib at [`56a0058`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) and specifies the transitive dependencies.

```sh
lake exe cache get
bash verify.sh
```

The script builds the library, compares the [definitions, signatures and axiom dependencies](verification/audit.log) with the recorded output and runs [kernel replay](verification/replay.log) on the project modules. For an additional check, run `bash verify.sh --nanoda` with `leanexport` and `nanoda_bin` available on the toolchain path. It exports the dependency closure of every `#print axioms` target in [Audit.lean](Audit.lean). The [Nanoda configuration](nanoda.json) allows only `propext`, `Classical.choice` and `Quot.sound`. See the [checker output](verification/nanoda.log).

The [manuscript checks](verify_papers.py) are separate. They validate file checksums, rebuild the PDFs and run finite examples. The Lean sources were developed by OpenAI coding agents for this project.
