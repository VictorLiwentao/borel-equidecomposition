module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Pointwise
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A uniform bipartite expansion estimate

Section 2, equation (2.1) in the uniform conull matching argument.  The
expansion property is needed only once, for the ambient domain and a
parameter determined by the covering family.  In particular the list
of motions is chosen *before* specifying either of the two vertex sets.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace BorelEquidecomposition

section Expansion
variable {G X : Type*} [Group G] [MulAction G X]

/-- All points reachable from a set by one member of a fixed finite list. -/
def motions (T : Finset G) (A : Set X) : Set X :=
  {x | ∃ g ∈ T, ∃ a ∈ A, g • a = x}

theorem motions_eq_biUnion (T : Finset G) (A : Set X) :
    motions T A = ⋃ g ∈ T, g • A := by
  ext x
  simp only [motions, mem_ofPred_eq, mem_iUnion, exists_prop]
  rfl

variable [MeasurableSpace X]

theorem measurableSet_motions [MeasurableConstSMul G X] (T : Finset G)
    {A : Set X} (hA : MeasurableSet A) : MeasurableSet (motions T A) := by
  rw [motions_eq_biUnion]
  exact T.measurableSet_biUnion fun g _ => hA.const_smul g

/-- Expansion in the ambient domain. We apply this only at finite measure. -/
def DomainExpansion (G : Type*) [Group G] [MulAction G X] (μ : Measure X)
    (P : Set X) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ R : Finset G, ∀ E ⊆ P, MeasurableSet E →
    min ((1 - θ) * μ.real P) (μ.real E / θ) ≤ μ.real (P ∩ motions R E)

/-- The one-sided neighbourhood condition.  Symmetry of the motions lets us
use the same list to verify this condition on the opposite side. -/
def NeighbourExpansion (μ : Measure X) (W : Finset G) (A B : Set X) : Prop :=
  ∀ E ⊆ A, MeasurableSet E →
    2 * μ.real E ≤ μ.real (B ∩ motions W E) ∨ μ.real B / 2 < μ.real (B ∩ motions W E)

/-- Any set covered by a finite family of translates has measure at most
the cardinality of the family times the measure of the translating set. -/
theorem measureReal_le_of_cover (μ : Measure X) [SMulInvariantMeasure G X μ]
    {T : Finset G} {D B : Set X} (hB : μ B ≠ ∞) (hc : D ⊆ motions T B) :
    μ.real D ≤ (T.card : ℝ) * μ.real B := by
  rw [motions_eq_biUnion] at hc
  have hu : μ (⋃ g ∈ T, g • B) < ∞ :=
    (measure_biUnion_finset_le T (fun g => g • B)).trans_lt <|
      ENNReal.sum_lt_top.mpr fun g _ => by simpa using hB.lt_top
  apply (measureReal_mono hc hu.ne).trans
  apply (measureReal_biUnion_finset_le T (fun g => g • B)).trans
  simp [Measure.real]

/-- A finite enlargement of the list of motions works for every target
covered by the same translates.  It may also be used with the sides reversed.
The hypotheses do not require equal measures at this stage. -/
theorem uniform_expansion [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (P : Set X) (T : Finset G) (hp : MeasurableSet P) (hpos : 0 < μ P)
    (hfin : μ P ≠ ∞) (hex : DomainExpansion G μ P) :
    ∃ W : Finset G, (∀ g ∈ W, g⁻¹ ∈ W) ∧
      ∀ A B : Set X, A ⊆ P → B ⊆ P → P ⊆ motions T B →
      0 < μ B ∧ μ B ≠ ∞ ∧ NeighbourExpansion μ W A B := by
  classical
  let V := insert (1 : G) T
  let q : ℝ := V.card
  have h1 : (1 : G) ∈ V := Finset.mem_insert_self _ _
  have hq1 : 1 ≤ q := by
    have hv : 1 ≤ V.card := Finset.card_pos.mpr ⟨1, h1⟩
    unfold q
    exact_mod_cast hv
  have hq : 0 < q := by linarith
  let θ := 1 / (4 * q)
  have ht : 0 < θ := by unfold θ; positivity
  have ht1 : θ < 1 := by
    unfold θ
    rw [div_lt_iff₀ (by positivity : 0 < 4 * q)]
    linarith
  obtain ⟨R, hR⟩ := hex θ ht ht1
  let F := (V ×ˢ R).image (fun p => p.1⁻¹ * p.2)
  let W := F ∪ F.image (·⁻¹)
  have hinv : ∀ g ∈ W, g⁻¹ ∈ W := by
    intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (by simpa using hk)
  have hword (t : G) (ht' : t ∈ V) (r : G) (hr : r ∈ R) : t⁻¹ * r ∈ W :=
    Finset.mem_union_left _ <| Finset.mem_image.mpr
      ⟨(t, r), Finset.mem_product.mpr ⟨ht', hr⟩, rfl⟩
  refine ⟨W, hinv, ?_⟩
  intro A B ha hb htb
  have hB : μ B ≠ ∞ := measure_ne_top_of_subset hb hfin
  have hvb : P ⊆ motions V B := by
    intro x hx
    obtain ⟨t, ht', h⟩ := htb hx
    exact ⟨t, Finset.mem_insert_of_mem ht', h⟩
  have hcov : μ.real P ≤ q * μ.real B := measureReal_le_of_cover μ hB hvb
  have hP : 0 < μ.real P := ENNReal.toReal_pos hpos.ne' hfin
  have hBpos : 0 < μ.real B :=
    pos_of_mul_pos_right (hP.trans_le hcov) hq.le
  refine ⟨?_, hB, ?_⟩
  · exact pos_of_ne_zero (fun hz => hBpos.ne' (by simp [Measure.real, hz]))
  intro E he hm
  let N := B ∩ motions W E
  have hn : μ N ≠ ∞ := measure_ne_top_of_subset inter_subset_left hB
  rcases min_le_iff.mp (hR E (he.trans ha) hm) with hlarge | hsmall
  · -- Near saturation of P leaves too little room for the omitted neighbours.
    right
    have hmiss : B \ N ⊆ P \ (P ∩ motions R E) := by
      rintro x ⟨hx, hx'⟩
      refine ⟨hb hx, ?_⟩
      rintro ⟨_, r, hr, y, hy, rfl⟩
      exact hx' ⟨hx, r, by simpa using hword 1 h1 r hr, y, hy, rfl⟩
    have hN : MeasurableSet (motions W E) := measurableSet_motions W hm
    have hle := measureReal_mono (μ := μ) hmiss
      (measure_ne_top_of_subset sdiff_subset hfin)
    have hP' := measureReal_sdiff (μ := μ)
      (inter_subset_left (s := P) (t := motions R E))
      (hp.inter (measurableSet_motions R hm)) hfin
    have hB' : μ.real (B \ N) + μ.real N = μ.real B := by
      have heq : B \ N = B \ motions W E := by unfold N; grind
      rw [heq]
      exact measureReal_sdiff_add_inter hN hB
    have herr : θ * μ.real P < μ.real B / 2 := by
      unfold θ
      rw [one_div, inv_mul_eq_div]
      rw [div_lt_iff₀ (by positivity : 0 < 4 * q)]
      nlinarith [mul_pos hq hBpos]
    change μ.real B / 2 < μ.real N
    linarith
  · -- Every enlarged point is a V-translate of a neighbour.
    left
    have hreach : P ∩ motions R E ⊆ motions V N := by
      rintro x ⟨hx, r, hr, y, hy, rfl⟩
      obtain ⟨t, ht', b, hb', htb'⟩ := hvb hx
      refine ⟨t, ht', b, ⟨hb', t⁻¹ * r, hword t ht' r hr, y, hy, ?_⟩, htb'⟩
      rw [mul_smul, ← htb', inv_smul_smul]
    have hle : μ.real E / θ ≤ q * μ.real N :=
      hsmall.trans (measureReal_le_of_cover μ hn hreach)
    unfold θ at hle
    rw [one_div, div_inv_eq_mul] at hle
    change 2 * μ.real E ≤ μ.real N
    apply le_of_mul_le_mul_left _ hq
    nlinarith [mul_nonneg hq.le (measureReal_nonneg (μ := μ) (s := E))]

end Expansion

section Covers

variable (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    [MulAction.IsPretransitive G X] [ContinuousConstSMul G X]

/-- A common finite list covers a compact set by translates of every ball
of the prescribed radius with centre in that compact set. -/
theorem uniform_ball_cover {P : Set X} (hp : IsCompact P) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Finset G, ∀ x ∈ P, P ⊆ motions T (Metric.ball x ρ) := by
  let U (g : G) := {p : X × X | dist (g⁻¹ • p.2) p.1 < ρ}
  have ho (g : G) : IsOpen (U g) :=
    isOpen_lt (((continuous_const_smul g⁻¹).comp continuous_snd).dist continuous_fst)
      continuous_const
  have hcov : P ×ˢ P ⊆ ⋃ g : G, U g := by
    rintro ⟨x, y⟩ _
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact mem_iUnion.mpr ⟨g, by simpa [U] using hρ⟩
  obtain ⟨T, ht⟩ := (hp.prod hp).elim_finite_subcover U ho hcov
  refine ⟨T, ?_⟩
  intro x hx y hy
  obtain ⟨g, hg⟩ := mem_iUnion.mp (ht (show (x, y) ∈ P ×ˢ P from ⟨hx, hy⟩))
  obtain ⟨hgt, hgxy⟩ := mem_iUnion.mp hg
  exact ⟨g, hgt, g⁻¹ • y, hgxy, smul_inv_smul g y⟩

variable {G}

/-- A finite cover of an open patch gives, by composition, a finite cover
of every compact set. -/
theorem compact_cover_of_open {P A U : Set X} {T : Finset G} (hp : IsCompact P)
    (ho : IsOpen U) (hne : U.Nonempty) (hc : U ⊆ motions T A) :
    ∃ V : Finset G, P ⊆ motions V A := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hcov : P ⊆ ⋃ g : G, g • U := by
    intro x _
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G u x
    exact mem_iUnion.mpr ⟨g, u, hu, hg⟩
  obtain ⟨F, hF⟩ := hp.elim_finite_subcover _ (fun g => ho.smul g) hcov
  refine ⟨(F ×ˢ T).image (fun p => p.1 * p.2), ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hgf, hgu⟩ := mem_iUnion.mp hg
  obtain ⟨v, hv, rfl⟩ := mem_smul_set.mp hgu
  obtain ⟨t, ht, a, ha, rfl⟩ := hc hv
  exact ⟨g * t, Finset.mem_image.mpr ⟨(g, t), Finset.mem_product.mpr ⟨hgf, ht⟩, rfl⟩,
    a, ha, mul_smul g t a⟩

end Covers

section Disjoint

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Shrink the open patch successively. Shrinking preserves all previous disjointness. -/
private theorem disjoint_pairs (F : Finset (G × G)) {P : Set X}
    (hp : (interior P).Nonempty)
    (hfree : ∀ g t : G, g ≠ t → interior {x : X | g • x = t • x} = ∅) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ P ∧ ∀ p ∈ F, p.1 ≠ p.2 →
      Disjoint (p.1⁻¹ • U) (p.2⁻¹ • U) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_, isOpen_interior, hp, interior_subset, by simp⟩
  | @insert p F _ ih =>
    obtain ⟨U, ho, hne, hsub, hdis⟩ := ih
    by_cases he : p.1 = p.2
    · refine ⟨U, ho, hne, hsub, ?_⟩
      intro q hq hqt
      rcases Finset.mem_insert.mp hq with rfl | h
      · contradiction
      · exact hdis _ h hqt
    have hx : ∃ x ∈ U, p.1⁻¹ • x ≠ p.2⁻¹ • x := by
      by_contra! hall
      have hf := hfree p.1⁻¹ p.2⁻¹ (fun h => he (inv_injective h))
      have hle : U ⊆ interior {x : X | p.1⁻¹ • x = p.2⁻¹ • x} :=
        interior_maximal (fun x hx => hall x hx) ho
      rw [hf] at hle
      exact hne.ne_empty (eq_empty_of_subset_empty hle)
    obtain ⟨x, hx, hneq⟩ := hx
    obtain ⟨V, W, hv, hw, hxv, hxw, hVW⟩ := t2_separation hneq
    let U' := U ∩ ((p.1⁻¹ • ·) ⁻¹' V) ∩ ((p.2⁻¹ • ·) ⁻¹' W)
    have hs : U' ⊆ U := inter_subset_left.trans inter_subset_left
    refine ⟨U', (ho.inter (hv.preimage (continuous_const_smul _))).inter
      (hw.preimage (continuous_const_smul _)), ⟨x, ⟨hx, hxv⟩, hxw⟩, hs.trans hsub, ?_⟩
    intro q hq hqt
    rcases Finset.mem_insert.mp hq with rfl | h
    · refine hVW.mono ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.1.2
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.2
    · exact (hdis q h hqt).mono (image_mono hs) (image_mono hs)

/-- A patch suitable for the first admissible inverse branch in Proposition 2.3. -/
theorem disjoint_open (T : Finset G) {P : Set X} (hp : (interior P).Nonempty)
    (hfree : ∀ g t : G, g ≠ t → interior {x : X | g • x = t • x} = ∅) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ P ∧
      ∀ g ∈ T, ∀ t ∈ T, g ≠ t → Disjoint (g⁻¹ • U) (t⁻¹ • U) := by
  obtain ⟨U, ho, hn, hsub, hdis⟩ := disjoint_pairs (T ×ˢ T) hp hfree
  exact ⟨U, ho, hn, hsub, fun g hg t ht h =>
    hdis (g, t) (Finset.mem_product.mpr ⟨hg, ht⟩) h⟩

end Disjoint

section Rigidity

variable {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MulAction G X] [FaithfulSMul G X]

/-- Distinct affine motions agree on no nonempty open set. -/
theorem affine_coincidence_empty (a : G → X →ᵃ[ℝ] X)
    (ha : ∀ g x, a g x = g • x) (g t : G) (hne : g ≠ t) :
    interior {x : X | g • x = t • x} = ∅ := by
  by_contra hf
  have hn := nonempty_iff_ne_empty.mpr hf
  have hag : a g = a t := by
    apply AffineMap.ext_on (isOpen_interior.affineSpan_eq_top hn)
    intro x hx
    rw [ha, ha]
    have hx' : x ∈ {z : X | g • z = t • z} := interior_subset hx
    exact hx'
  apply hne
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [← ha, ← ha, hag]

/-- Mazur–Ulam discharges the rigidity hypothesis of the disjoint-open-patch
argument for any faithful action by isometries of a real normed space. -/
theorem isometry_coincidence_empty [IsIsometricSMul G X] (g t : G) (hne : g ≠ t) :
    interior {x : X | g • x = t • x} = ∅ := by
  let a (k : G) : X →ᵃ[ℝ] X :=
    (IsometryEquiv.constSMul k : X ≃ᵢ X).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  exact affine_coincidence_empty a (fun _ _ => rfl) g t hne

end Rigidity

section Graph

variable {G X : Type*} [Group G] [MulAction G X]

/-- The bipartite relation on the two copies of the domain. -/
def motionGraph (W : Finset G) (A B : Set X) : Set (X × X) :=
  {p | p.1 ∈ A ∧ p.2 ∈ B ∧ ∃ w ∈ W, w • p.1 = p.2}

theorem measurableSet_motionGraph [MeasurableSpace X] [MeasurableEq X]
    [MeasurableConstSMul G X] (W : Finset G) {A B : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) : MeasurableSet (motionGraph W A B) := by
  have h : motionGraph W A B = (A ×ˢ B) ∩ ⋃ w ∈ W, {p : X × X | w • p.1 = p.2} := by
    ext p
    simp [motionGraph, and_assoc]
  rw [h]
  exact (ha.prod hb).inter (W.measurableSet_biUnion fun w _ =>
    measurableSet_eq_fun ((measurable_const_smul w).comp measurable_fst) measurable_snd)

/-- Both fibres are finite, even if some motions coincide at a vertex. -/
theorem finite_motionGraph (W : Finset G) (A B : Set X) (x : X) :
    {y | (x, y) ∈ motionGraph W A B}.Finite ∧
    {y | (y, x) ∈ motionGraph W A B}.Finite := by
  constructor
  · apply (W.finite_toSet.image (fun w => w • x)).subset
    rintro y ⟨_, _, w, hw, he⟩
    exact ⟨w, hw, he⟩
  · apply (W.finite_toSet.image (fun w => w⁻¹ • x)).subset
    rintro y ⟨_, _, w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    change w • y = x at he
    change w⁻¹ • x = y
    rw [← he, inv_smul_smul]

theorem motionGraph_neighbours (W : Finset G) {A B E : Set X} (he : E ⊆ A) :
    {y | ∃ x ∈ E, (x, y) ∈ motionGraph W A B} = B ∩ motions W E := by
  ext y
  constructor
  · rintro ⟨x, hx, _, hy, w, hw, h⟩
    exact ⟨hy, w, hw, x, hx, h⟩
  · rintro ⟨hy, w, hw, x, hx, h⟩
    exact ⟨x, hx, he hx, hy, w, hw, h⟩

theorem motionGraph_symm {W : Finset G} (hs : ∀ w ∈ W, w⁻¹ ∈ W)
    {A B : Set X} {x y : X} (h : (x, y) ∈ motionGraph W A B) :
    (y, x) ∈ motionGraph W B A := by
  obtain ⟨hx, hy, w, hw, h⟩ := h
  refine ⟨hy, hx, w⁻¹, hs _ hw, ?_⟩
  change w • x = y at h
  change w⁻¹ • y = x
  rw [← h, inv_smul_smul]

end Graph

section Amplification

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] {μ : Measure X}

/-- A single quantitative expansion estimate suffices. The finite list for
arbitrary accuracy is obtained by iterating the one-step enlargement
and retaining the identity at each step. -/
theorem DomainExpansion.of_growth {P : Set X} {S : Finset G} {c : ℝ}
    (hp : MeasurableSet P) (hfin : μ P ≠ ∞) (hpos : 0 < μ.real P) (hc : 0 < c)
    (hstep : ∀ E ⊆ P, MeasurableSet E →
      μ.real E + c * μ.real E * (μ.real P - μ.real E) ≤ μ.real (P ∩ motions S E)) :
    DomainExpansion G μ P := by
  classical
  intro θ ht _
  let a := 1 + c * θ * μ.real P
  let b := (1 - θ) * μ.real P
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have hi (n : ℕ) : ∃ R : Finset G, ∀ E ⊆ P, MeasurableSet E →
      min b (a ^ n * μ.real E) ≤ μ.real (P ∩ motions R E) := by
    induction n with
    | zero =>
      refine ⟨{1}, ?_⟩
      intro E he _
      rw [pow_zero, one_mul]
      refine (min_le_right _ _).trans (measureReal_mono ?_
        (measure_ne_top_of_subset inter_subset_left hfin))
      intro x hx
      exact ⟨he hx, 1, Finset.mem_singleton_self _, x, hx, one_smul _ _⟩
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      let V := R ∪ (S ×ˢ R).image (fun p => p.1 * p.2)
      refine ⟨V, ?_⟩
      intro E he hm
      let D := P ∩ motions R E
      have hv : μ (P ∩ motions V E) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
      have hd : MeasurableSet D := hp.inter (measurableSet_motions R hm)
      by_cases hb : b ≤ μ.real D
      · refine (min_le_left _ _).trans (hb.trans (measureReal_mono ?_ hv))
        rintro x ⟨hx, g, hg, y, hy, rfl⟩
        exact ⟨hx, g, Finset.mem_union_left _ hg, y, hy, rfl⟩
      have hbound : a ^ n * μ.real E ≤ μ.real D :=
        (min_le_iff.mp (hR E he hm)).resolve_left hb
      have hest : θ * μ.real P ≤ μ.real P - μ.real D := by
        unfold b at hb
        linarith
      have hscale := mul_le_mul_of_nonneg_left hest
        (mul_nonneg hc.le (measureReal_nonneg (μ := μ) (s := D)))
      refine (min_le_right _ _).trans ?_
      rw [pow_succ', mul_assoc]
      apply (mul_le_mul_of_nonneg_left hbound (show 0 ≤ a by linarith)).trans
      have grow : a * μ.real D ≤ μ.real D + c * μ.real D * (μ.real P - μ.real D) := by
        unfold a
        linarith only [hscale]
      refine grow.trans ((hstep D inter_subset_left hd).trans (measureReal_mono ?_ hv))
      rintro x ⟨hx, s, hs, y, ⟨_, r, hr, z, hz, rfl⟩, rfl⟩
      exact ⟨hx, s * r, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(s, r), Finset.mem_product.mpr ⟨hs, hr⟩, rfl⟩), z, hz, mul_smul s r z⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / θ) ha
  obtain ⟨R, hR⟩ := hi n
  refine ⟨R, ?_⟩
  intro E he hm
  refine le_trans (min_le_min_left b ?_) (hR E he hm)
  simpa [div_eq_mul_inv, mul_comm] using
    (mul_le_mul_of_nonneg_right hn.le (measureReal_nonneg (μ := μ) (s := E)))

/-- Grabowski–Máthé–Pikhurko, Lemma 2.5, for exact finite covers.  The
same finite list may always be obtained by taking unions and inverses.
Working with the whole union avoids choosing a translate of large overlap. -/
theorem DomainExpansion.transfer [SMulInvariantMeasure G X μ] {A B : Set X}
    (hex : DomainExpansion G μ A) (ha : MeasurableSet A)
    (hfa : μ A ≠ ∞) (hfb : μ B ≠ ∞)
    (T : Finset G) (hab : A ⊆ motions T B) (hba : B ⊆ motions T A) :
    DomainExpansion G μ B := by
  classical
  intro θ ht ht1
  let F := insert (1 : G) (T ∪ T.image (·⁻¹))
  let q : ℝ := F.card
  have hq1 : 1 ≤ q := by
    have hf : 1 ≤ F.card := Finset.card_pos.mpr ⟨1, Finset.mem_insert_self _ _⟩
    unfold q
    exact_mod_cast hf
  have hq : 0 < q := by linarith
  have hf (t : G) (h : t ∈ T) : t ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hinv (t : G) (h : t ∈ T) : t⁻¹ ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  have hcov : μ.real A ≤ q * μ.real B := by
    apply measureReal_le_of_cover μ (T := F) hfb
    intro x hx
    obtain ⟨t, ht', h⟩ := hab hx
    exact ⟨t, hf t ht', h⟩
  let δ := θ / (q * q)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ < 1 := by
    unfold δ
    rw [div_lt_iff₀ (by positivity : 0 < q * q)]
    nlinarith
  obtain ⟨R, hr⟩ := hex δ hδ hδ1
  let W := (F ×ˢ R ×ˢ F).image (fun p => p.1 * (p.2.1 * p.2.2))
  have hw (s : G) (hs : s ∈ F) (r : G) (hr : r ∈ R) (t : G) (ht : t ∈ F) :
      s * (r * t) ∈ W :=
    Finset.mem_image.mpr ⟨(s,r,t), Finset.mem_product.mpr
      ⟨hs, Finset.mem_product.mpr ⟨hr,ht⟩⟩,rfl⟩
  refine ⟨W, ?_⟩
  intro E he hm
  let D := A ∩ motions F E
  let H := A ∩ motions R D
  let N := B ∩ motions W E
  have hmd : MeasurableSet D := ha.inter (measurableSet_motions F hm)
  have hmh : MeasurableSet H := ha.inter (measurableSet_motions R hmd)
  have hmap (s : G) (hs : s ∈ F) {x} (hx : x ∈ H) : s • x ∈ motions W E := by
    obtain ⟨_, r, hR, y, ⟨_, t, ht', z, hz, rfl⟩, rfl⟩ := hx
    exact ⟨s * (r * t), hw s hs r hR t ht', z, hz, by rw [mul_smul, mul_smul]⟩
  rcases min_le_iff.mp (hr D inter_subset_left hmd) with hlarge | hsmall
  · refine (min_le_left _ _).trans ?_
    have hmiss : B \ motions W E ⊆ motions F (A \ H) := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨t, ht', y, hy, rfl⟩ := hba hx
      exact ⟨t, hf _ ht', y, ⟨hy, fun hy' => hx' (hmap t (hf _ ht') hy')⟩, rfl⟩
    have hmiss' : μ.real (B \ motions W E) ≤ q * μ.real (A \ H) :=
      measureReal_le_of_cover μ (measure_ne_top_of_subset sdiff_subset hfa) hmiss
    have hsub : μ.real (A \ H) ≤ δ * μ.real A := by
      rw [measureReal_sdiff inter_subset_left hmh hfa]
      change (1 - δ) * μ.real A ≤ μ.real H at hlarge
      linarith
    have h' : μ.real (B \ motions W E) ≤ θ * μ.real B := by
      calc
        _ ≤ q * (δ * (q * μ.real B)) :=
          hmiss'.trans (mul_le_mul_of_nonneg_left (hsub.trans
            (mul_le_mul_of_nonneg_left hcov hδ.le)) hq.le)
        _ = _ := by unfold δ; field_simp
    have hsplit := measureReal_sdiff_add_inter (measurableSet_motions W hm) hfb
    linarith
  · refine (min_le_right _ _).trans ?_
    have hreach : E ⊆ motions F D := by
      intro x hx
      obtain ⟨t, ht', y, hy, heq⟩ := hba (he hx)
      exact ⟨t, hf _ ht', y, ⟨hy, t⁻¹, hinv _ ht', x, hx, by rw [← heq, inv_smul_smul]⟩, heq⟩
    have hreach' : H ⊆ motions F N := by
      intro x hx
      obtain ⟨t, ht', y, hy, heq⟩ := hab hx.1
      refine ⟨t, hf _ ht', y, ⟨hy, ?_⟩, heq⟩
      have hh := hmap _ (hinv t ht') hx
      rwa [← heq, inv_smul_smul] at hh
    have h1 : μ.real E ≤ q * μ.real D :=
      measureReal_le_of_cover μ (measure_ne_top_of_subset inter_subset_left hfa) hreach
    have h2 : μ.real H ≤ q * μ.real N :=
      measureReal_le_of_cover μ (measure_ne_top_of_subset inter_subset_left hfb) hreach'
    have h3 : μ.real D ≤ q * μ.real N * δ := (div_le_iff₀ hδ).mp (hsmall.trans h2)
    apply (div_le_iff₀ ht).mpr
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 hq.le).trans ?_)
    change q * (q * μ.real N * δ) ≤ μ.real N * θ
    apply le_of_eq
    unfold δ
    field_simp

/-- A pair of bounded densities cannot overlap much more than the sets
they approximate. All measures below are the ambient measure. -/
theorem overlap_estimate {A B : Set X} {f g : X → ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hfa : μ A ≠ ∞) (hfb : μ B ≠ ∞)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hbf : ∀ x, f x ∈ Icc 0 1) (hbg : ∀ x, g x ∈ Icc 0 1) :
    (∫ x, f x * g x ∂μ) ≤ μ.real (A ∩ B) +
      ((∫ x, |f x - A.indicator 1 x| ∂μ) + ∫ x, |g x - B.indicator 1 x| ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ :=
    hf.mul_bdd hg.aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbg x).1]
        exact (hbg x).2)
  have hA : Integrable (A.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff ha).mpr (integrableOn_const hfa)
  have hB : Integrable (B.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff hb).mpr (integrableOn_const hfb)
  have hAB : Integrable ((A ∩ B).indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff (ha.inter hb)).mpr
      (integrableOn_const (measure_ne_top_of_subset inter_subset_left hfa))
  have h₁ : Integrable (fun x => |f x - A.indicator 1 x|) μ := (hf.sub hA).abs
  have h₂ : Integrable (fun x => |g x - B.indicator 1 x|) μ := (hg.sub hB).abs
  have ht : Integrable (fun x => |f x - A.indicator 1 x| + |g x - B.indicator 1 x|) μ := h₁.add h₂
  rw [← integral_indicator_one (ha.inter hb), ← integral_add h₁ h₂,
    ← integral_add hAB ht]
  refine integral_mono hfg (hAB.add ht) ?_
  intro x
  dsimp only
  have hxf : f x * g x ≤ f x := mul_le_of_le_one_right (hbf x).1 (hbg x).2
  have hxg : f x * g x ≤ g x := mul_le_of_le_one_left (hbg x).1 (hbf x).2
  by_cases hxa : x ∈ A
  · by_cases hxb : x ∈ B
    · rw [indicator_of_mem (show x ∈ A ∩ B from ⟨hxa,hxb⟩)]
      exact (hxf.trans (hbf x).2).trans
        (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    · rw [indicator_of_notMem (show x ∉ A ∩ B from fun h => hxb h.2),
        indicator_of_notMem hxb, sub_zero, zero_add]
      exact (hxg.trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [indicator_of_notMem (show x ∉ A ∩ B from fun h => hxa h.1),
      indicator_of_notMem hxa, sub_zero, zero_add]
    exact (hxf.trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- A mixing criterion on one domain P.  For a spherical shell take f to
be the translated angular average of E and g the angular average of its
complement in the shell. The lower estimate is geometric, and the error
estimate is the only input needed from the spherical spectral gap. -/
theorem DomainExpansion.of_overlap [SMulInvariantMeasure G X μ] {P : Set X}
    (hp : MeasurableSet P) (hfin : μ P ≠ ∞) (hpos : 0 < μ.real P)
    (S : Finset G) (t : G) {κ C : ℝ} (hk : 0 < κ) (hc : 0 ≤ C)
    (hav : ∀ E ⊆ P, MeasurableSet E → ∃ f g : X → ℝ,
      Integrable f μ ∧ Integrable g μ ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x, g x ∈ Icc 0 1) ∧
      κ * μ.real E * μ.real (P \ E) ≤ (∫ x, f x * g x ∂μ) ∧
      (∫ x, |f x - (t • E).indicator 1 x| ∂μ) +
        (∫ x, |g x - (P \ E).indicator 1 x| ∂μ) ≤ C * μ.real ((P ∩ motions S E) \ E)) :
    DomainExpansion G μ P := by
  classical
  let V := insert (1 : G) (insert t S)
  refine DomainExpansion.of_growth (S := V) (c := κ / (1 + C))
    hp hfin hpos (by positivity) ?_
  intro E he hm
  obtain ⟨f, g, hf, hg, hbf, hbg, hl, hu⟩ := hav E he hm
  let D := P ∩ motions V E
  have hfd : μ D ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have hfe := measure_ne_top_of_subset he hfin
  have hft : μ (t • E) ≠ ∞ := by rwa [measure_smul]
  have hest := overlap_estimate (hm.const_smul t) (hp.diff hm)
    hft (measure_ne_top_of_subset sdiff_subset hfin) hf hg hbf hbg
  have hs : E ⊆ D := fun x hx =>
    ⟨he hx, 1, Finset.mem_insert_self _ _, x, hx, one_smul _ _⟩
  have ht : (t • E) ∩ (P \ E) ⊆ D \ E := by
    rintro x ⟨hx, hxp, hxe⟩
    exact ⟨⟨hxp, t, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx⟩, hxe⟩
  have hs' : (P ∩ motions S E) \ E ⊆ D \ E := by
    rintro x ⟨⟨hxp, s, hs', h⟩, hxe⟩
    exact ⟨⟨hxp, s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs'), h⟩, hxe⟩
  have hfde : μ (D \ E) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hfd
  have hbound := (hl.trans hest).trans (add_le_add (measureReal_mono ht hfde)
    (hu.trans (mul_le_mul_of_nonneg_left (measureReal_mono hs' hfde) hc)))
  rw [measureReal_sdiff he hm hfin, measureReal_sdiff hs hm hfd] at hbound
  change _ ≤ μ.real D
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [hbound]

end Amplification

section Transfer

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    [MulAction.IsPretransitive G X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [SMulInvariantMeasure G X μ]

/-- In a transitive action it suffices to establish expansion on one
compact set with interior, for instance a fixed closed annulus. -/
theorem DomainExpansion.all_compact {A : Set X} (h : DomainExpansion G μ A)
    (ha : IsCompact A) (hai : (interior A).Nonempty) :
    ∀ P : Set X, IsCompact P → (interior P).Nonempty → DomainExpansion G μ P := by
  classical
  intro P hp hpi
  have hcover (D : Set X) : interior D ⊆ motions ({1} : Finset G) D := by
    intro x hx
    exact ⟨1, Finset.mem_singleton_self _, x, interior_subset hx, one_smul _ _⟩
  obtain ⟨F, hf⟩ := compact_cover_of_open hp isOpen_interior hai (hcover A)
  obtain ⟨V, hv⟩ := compact_cover_of_open ha isOpen_interior hpi (hcover P)
  refine h.transfer ha.measurableSet ha.measure_lt_top.ne hp.measure_lt_top.ne (F ∪ V) ?_ ?_
  · intro x hx
    obtain ⟨v, hv', h'⟩ := hv hx
    exact ⟨v, Finset.mem_union_right _ hv', h'⟩
  · intro x hx
    obtain ⟨v, hv', h'⟩ := hf hx
    exact ⟨v, Finset.mem_union_left _ hv', h'⟩

end Transfer
end BorelEquidecomposition
