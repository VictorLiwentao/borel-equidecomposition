# Borel equidecomposition in Lean 4

**Theorem 1.1 is formalized in both parts for every Euclidean dimension $d\ge 3$.** The proof includes the two analytic inputs, the conull matching, and the repair of the null sets. It also proves the Euclidean instances of Theorems A and B. The four other geometric actions in the paper lie outside this verification.

[Manuscript](paper/paper.pdf) · [Section 8](paper/paper.tex#L1537) · [Lean library](BorelEquidecomposition.lean) · [Spectral gap proof](SPECTRAL-GAP.md) · [Audit](Audit.lean) · [Reproduce the checks](#reproduce-the-checks)

## What Lean proves

| Mathematical statement | Lean declaration |
|---|---|
| The [original question](euclidean/target.json) in real three-space | [`Euclidean.borel_equidecomposition`](BorelEquidecomposition/SpectralGap.lean#L55) |
| One finite list in dimension three for fixed outer and inner radii | [`Euclidean.uniform_borel_equidecomposition`](BorelEquidecomposition/SpectralGap.lean#L46) |
| Both parts of [Theorem 1.1](paper/paper.tex#L94) for every $d\ge 3$ | [`Euclidean.equidecomposition`](BorelEquidecomposition/AllDimensions.lean#L52) |
| Classification with an arbitrary Borel target, Euclidean Theorem A | [`Euclidean.classification`](BorelEquidecomposition/AllDimensions.lean#L45) |
| Uniformity with common compact region and common covering family, Euclidean Theorem B | [`Euclidean.uniform`](BorelEquidecomposition/AllDimensions.lean#L41) |

For the original question, [the fully expanded statement](BorelEquidecomposition/Explicit.lean#L49) uses only Mathlib types and predicates. It deletes unused motions and numbers the nonempty pieces by $0,\ldots,n-1$. Compare [the signature printed by Lean](verification/audit.log#L235) with [Marks, §4 after Theorem 4.1](https://math.berkeley.edu/~marks/papers/measurable_graph_comb.pdf#page=10). The [general Euclidean statement](verification/audit.log#L255) also addresses the higher-dimensional formulation in [Grabowski, Máthé and Pikhurko, §9](https://arxiv.org/pdf/1601.02958v6#page=51).

The space is `EuclideanSpace ℝ (Fin d)` with Borel sets and Lebesgue volume. Each member of [`Direct d`](BorelEquidecomposition/Euclidean.lean#L27) is an affine isometry whose linear part has determinant one. Translations are included. A [`Partition W A B`](BorelEquidecomposition/Partition.lean#L17) gives measurable pieces indexed by a finite set of motions. Their pairwise disjoint union is exactly $A$. Their images under the indicated motions are pairwise disjoint and have union exactly $B$. Both equalities include every exceptional point.

In the uniform conclusion the quantifiers matter. Given $d,R,\rho$ with $d\ge3$ and $\rho>0$, Lean proves the existence of a single finite list $W$. Every eligible pair $A,B$ in the closed ball of radius $R$, each containing some open ball of radius $\rho$, uses motions from $W$. The ball centres and the pieces can depend on the pair. The argument proves existence and gives no algorithm for computing those pieces.

## The two analytic inputs

[The reduction](BorelEquidecomposition/Reduction.lean#L38) separates the proof into matching and repair. Matching needs expansion, while repair needs a uniform lower bound for displacement of singular probabilities. [The dimension-three proof](BorelEquidecomposition/SpectralGap.lean) derives both from the same finite set of rotations. [The dimension induction](BorelEquidecomposition/AllDimensions.lean) propagates them separately.

### Starting in three dimensions

The [spherical spectral gap](SPECTRAL-GAP.md) says that the sum of squared displacements under finitely many rotations controls the variance of every real square-integrable function on the unit two-sphere. The proof in this library constructs a family using quaternion words, a trace bound on each polynomial layer and a probabilistic choice of extra rotations.

How does an estimate for functions apply to a probability supported on a null set? First apply it to indicators, then [integrate over superlevel sets](BorelEquidecomposition/AngularTVBound.lean) of a bounded density. For a general probability, [smooth by averaging over small caps](BorelEquidecomposition/AngularTV.lean#L200) and pass to a weak limit. Caps commute with rotations, so this procedure does not increase the displacement. [Thin radial shells](BorelEquidecomposition/AngularLift.lean#L181) lift the resulting total variation bound to angular averaging about any centre in space.

1. **Displacing singular probabilities.** [Average about the origin, then a unit vector, then the origin](BorelEquidecomposition/SphericalReduction.lean#L22). The output is absolutely continuous with respect to volume for every input probability. The [height distribution](BorelEquidecomposition/Zonal.lean#L133) on the two-sphere is uniform on $[-1,1]$, which supplies the [radial distribution after changing centre](BorelEquidecomposition/Axis.lean). The first average assigns zero mass to the second centre. A singular starting measure and the final measure have total variation distance two. The triangle inequality and the angular estimates therefore give [a fixed positive displacement](BorelEquidecomposition/SpectralGap.lean#L27) by one of finitely many motions. Compare K. Slutsky, [*The Borel Ruziewicz problem*, Proposition 6.9 and Theorem 5.8](https://arxiv.org/pdf/2611.24066v1).
2. **Expanding a compact shell.** Start on $1\le\lVert x\rVert\le 3/2$. [Average the direction, translate by a unit vector and average again](BorelEquidecomposition/Shell.lean#L78). The resulting probability dominates a fixed positive multiple of volume on the shell. If a Borel subset barely grew under the finite motions, the angular error would be small. The lower bound forces mass to reach its complement, giving [quantitative growth](BorelEquidecomposition/AngularGrowth.lean). [Iteration and covering](BorelEquidecomposition/Expansion.lean#L369) yield expansion on every compact region with interior. Compare Ł. Grabowski, A. Máthé and O. Pikhurko, [*Measurable equidecompositions for group actions with an expansion property*, Example 1.9(i) and Theorem 1.11](https://arxiv.org/pdf/1601.02958v6#page=7).

### Adding one coordinate

The formal proof uses [product coordinates](BorelEquidecomposition/Split.lean) in $\mathbb R^{d+1}=\mathbb R\times\mathbb R^d$. A direct motion of the last $d$ coordinates lifts to a direct motion fixing the first coordinate. The extra change of coordinates is a quarter turn, so it also preserves orientation.

**Expansion.** Consider a Borel set $E$ in the cube $P=[-1,1]^{d+1}$. [Round each fibre](BorelEquidecomposition/FiberExpansion.lean) to the full lower-dimensional cube or the empty set. If the finite motions enlarge the set inside $P$ by volume $\delta$, the result is a cylinder $C$ with $|E\mathbin{\triangle} C|\le4\delta$. Let $g$ be the quarter turn. The cylinder $C$ depends on the first coordinate and $g^{-1}C$ depends on the second. Their [independence in the cube](BorelEquidecomposition/CoordinateMix.lean) gives

$$
|C\setminus g^{-1}C|\,|P|=|C|(|P|-|C|).
$$

Adding $g$ and the identity to the list gives [the bound](BorelEquidecomposition/CylinderGrowth.lean) $|E|(|P|-|E|)\le13|P|\delta$, with $\delta$ now the growth for the enlarged list. This proves [expansion in the next dimension](BorelEquidecomposition/CubeExpansion.lean).

**Displacement.** A singular probability can give full mass to an exceptional family of fibres. Start with a Borel null set of full probability and saturate it under the finite family of lifted motions. Fubini gives null sections away from a Lebesgue null set of first coordinates. If the exceptional cylinder carries at most half the probability, the regular part has mass at least one half and every section of this part is null. Otherwise, [change coordinates](BorelEquidecomposition/ProductGap.lean) so the exceptional cylinder has a null section at every height, and saturate the resulting null base under the lower-dimensional motions. This uses the second, conjugated family of motions.

In either case there is a Borel set of mass at least one half with all sections null, invariant under the chosen family of motions. On compact subsets the lower-dimensional gap gives a continuous divergence witness on each section. Strict positivity persists for nearby sections, so [finitely many witnesses suffice](BorelEquidecomposition/ProductGapFields.lean). The choice depends only on the fixed coordinate. [Integrating the resulting field](BorelEquidecomposition/ProductGapIntegral.lean) and controlling what was lost in taking the compact subset yields a positive uniform displacement in dimension $d+1$.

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
| §3, Lemma 3.1 | [TV witnesses](BorelEquidecomposition/Separation.lean#L327), [separation](BorelEquidecomposition/Separation.lean#L194), [threshold selection](BorelEquidecomposition/Threshold.lean#L554) | From displacement, continuous tests and separation give local fields. Averaging over a shared threshold produces a Borel field with pointwise divergence control. |
| §3, Lemma 3.2 | [Integer compression](BorelEquidecomposition/Compression.lean#L389) | Rounding, finite labels and iteration give an injection with bounded word length. |
| §4 | [Scaling](BorelEquidecomposition/Scale.lean#L63), [covering](BorelEquidecomposition/Balls.lean#L142), [folding](BorelEquidecomposition/Folding.lean#L205), [absorption](BorelEquidecomposition/Absorption.lean#L57) | Conjugating by dilations preserves the allowed motions. The formal proof uses overlapping balls in place of half-open cubes and retains a chosen ball index in the label. |
| §2, Proposition 2.3 | [Repair](BorelEquidecomposition/Repair.lean#L123), [Schröder–Bernstein](BorelEquidecomposition/Bernstein.lean#L17), [pieces](BorelEquidecomposition/Partition.lean#L23) | Saturate both exceptional sets and build two injections, then a pointwise bijection and a disjoint partition. |
| §1 | [Necessity](BorelEquidecomposition/Classification.lean#L39), [classification](BorelEquidecomposition/Reduction.lean#L28), [uniformity](BorelEquidecomposition/Reduction.lean#L38) | Necessity is proved without the analytic inputs. For the Euclidean converse the common finite list for fixed radii is chosen before $A,B$. |
| §5 | [Local packing](BorelEquidecomposition/LocalPacking.lean#L41) | Abstract single-scale criterion. The applications to the other actions in §§5–7 are outside the formalized results. |

There is also a [shorter route](BorelEquidecomposition/Upgrade.lean#L49) to a nonuniform partition. Given the displacement gap, a partition measurable for the completion is equivalent to a Borel one for the Euclidean domains. [Restriction to conull Borel pieces](BorelEquidecomposition/Completion.lean#L126) supplies the matching. This route takes a completed-measure partition as input. Its existence for equal-volume sets is the content of [Grabowski, Máthé and Pikhurko, Theorem 1.2](https://arxiv.org/pdf/1601.02958v6#page=2) in this case.

## Recorded verification

The root import reaches all **82 project modules**. Lean's kernel replay covered that complete list. The axiom audit covers **83 distinct declarations**, including the two final theorem signatures and both induction steps. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The separate Nanoda run checked **56,977 declarations** in their combined dependency closure, including library dependencies.

These checks certify the Lean declarations. The paper includes additional settings and uses different arguments at several steps. The [statement comparison](#what-lean-proves) describes the scope.

## Reproduce the checks

Install Lean through elan. The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake manifest](lake-manifest.json) pins Mathlib at [`56a0058`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) and specifies the transitive dependencies.

```sh
lake exe cache get
bash verify.sh
```

The script builds the library, compares the [definitions, signatures and axiom dependencies](verification/audit.log) with the recorded output and runs [kernel replay](verification/replay.log) on the project modules. For an additional check, run `bash verify.sh --nanoda` with `leanexport` and `nanoda_bin` available on the toolchain path. It exports the dependency closure of every `#print axioms` target in [Audit.lean](Audit.lean). The [Nanoda configuration](nanoda.json) allows only `propext`, `Classical.choice` and `Quot.sound`. See the [checker output](verification/nanoda.log).

### Compare the statements

[Challenge.lean](Challenge.lean) contains the definitions and the compared theorems without proofs and imports only Mathlib. The build therefore reports `sorry` for that file. [Solution.lean](Solution.lean) proves the same statements from the library. On Linux with bubblewrap, `lake comparator` checks that the statements and definitions agree and that the proofs use only the three permitted axioms.

`lake env lean verification/Compared.lean` checks the axiom dependencies of every declaration in the project modules, including private ones.

### Manuscript files

The [manuscript checks](verify_papers.py) are separate. They validate file checksums, rebuild the PDFs and run finite examples. The Lean sources were developed by OpenAI coding agents for this project.
