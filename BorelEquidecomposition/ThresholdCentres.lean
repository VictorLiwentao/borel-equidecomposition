module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Function.Jacobian
public import BorelEquidecomposition.Separation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Displacement from two centres

Section 4, Proposition 4.1. The final theorem isolates the one-centre
estimate and the radial geometric data as explicit inputs. It does not
assert that a specific action has a spherical spectral gap.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace BorelEquidecomposition
namespace Centres
variable {X : Type*} [MeasurableSpace X]

/-- Total variation with the convention of the manuscript, so that
singular probability measures have distance two. -/
def tv (μ ν : ProbabilityMeasure X) : ℝ :=
  ((μ : Measure X).toSignedMeasure - (ν : Measure X).toSignedMeasure).totalVariation.real univ

theorem tv_triangle (μ ν ρ : ProbabilityMeasure X) :
    tv μ ρ ≤ tv μ ν + tv ν ρ := by
  let a := (μ : Measure X).toSignedMeasure
  let b := (ν : Measure X).toSignedMeasure
  let c := (ρ : Measure X).toSignedMeasure
  have h : (a-c).totalVariation ≤ (a-b).totalVariation + (b-c).totalVariation := by
    have he : a-c = (a-b) + (b-c) := by abel
    simp only [SignedMeasure.totalVariation_eq_variation, he]
    exact VectorMeasure.variation_add_le
  change (a-c).totalVariation.real univ ≤ (a-b).totalVariation.real univ +
      (b-c).totalVariation.real univ
  rw [← measureReal_add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h univ)

lemma event_le (μ ν : ProbabilityMeasure X) {E : Set X} (he : MeasurableSet E) :
    2 * ((μ : Measure X).real E - (ν : Measure X).real E) ≤ tv μ ν := by
  let s := (μ : Measure X).toSignedMeasure - (ν : Measure X).toSignedMeasure
  have h := s.norm_le_totalVariation E
  have h' := s.norm_le_totalVariation Eᶜ
  unfold tv
  rw [Real.norm_eq_abs, show s E = _ from Measure.toSignedMeasure_sub_apply he] at h
  rw [Real.norm_eq_abs, show s Eᶜ = _ from Measure.toSignedMeasure_sub_apply he.compl,
    measureReal_compl he, measureReal_compl he] at h'
  simp only [probReal_univ] at h'
  rw [measureReal_compl he] at h'
  change _ ≤ s.totalVariation.real univ
  linarith [le_trans (le_abs_self _) h, le_trans (neg_le_abs _) h']

lemma tv_event (μ ν : ProbabilityMeasure X) :
    ∃ E, MeasurableSet E ∧ tv μ ν = 2 * ((μ : Measure X).real E - (ν : Measure X).real E) :=
  Separation.tv_witness _ _

lemma tv_singular (μ ν : ProbabilityMeasure X) (h : (μ : Measure X) ⟂ₘ (ν : Measure X)) :
    2 ≤ tv μ ν := by
  obtain ⟨E, he, hμ, hν⟩ := h
  have h' := event_le μ ν he.compl
  rw [measureReal_compl he, probReal_univ, measureReal_def, measureReal_def,
    hμ, hν, ENNReal.toReal_zero, sub_zero, sub_zero, mul_one] at h'
  exact h'

section Randomization

variable {Ω : Type*} [MeasurableSpace Ω] (σ : ProbabilityMeasure Ω) (T : Ω × X → X)

/-- Apply a random map to the input with fresh randomness. Stabilizer
averaging is the special case in which σ is Haar probability. -/
def avg (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨Measure.map T ((σ : Measure Ω).prod (μ : Measure X)), inferInstance⟩

lemma event_avg (hm : Measurable T) (μ : ProbabilityMeasure X)
    {E : Set X} (he : MeasurableSet E) :
    let f := fun a : Ω ↦ (μ : Measure X).real ((fun x ↦ T (a,x)) ⁻¹' E)
    Integrable f (σ : Measure Ω) ∧
      (avg σ T μ : Measure X).real E = ∫ a, f a ∂(σ : Measure Ω) := by
  let Y := T ⁻¹' E
  have hy : MeasurableSet Y := hm he
  let h := Y.indicator (1 : Ω × X → ℝ)
  have hi : Integrable h ((σ : Measure Ω).prod (μ : Measure X)) :=
    (integrable_const (1 : ℝ)).indicator hy
  have e (a : Ω) : (∫ x, h (a, x) ∂(μ : Measure X)) =
      (μ : Measure X).real ((fun x ↦ T (a,x)) ⁻¹' E) := by
    have hpre : MeasurableSet (Prod.mk a ⁻¹' Y) := measurable_prodMk_left hy
    have ee : (fun x ↦ h (a,x)) = (Prod.mk a ⁻¹' Y).indicator (1 : X → ℝ) := by
      ext x
      simp only [h, Set.indicator, mem_preimage, Pi.one_apply]
      split <;> split <;> first | rfl | contradiction
    rw [ee, integral_indicator_one hpre]
    rfl
  constructor
  · simpa only [e] using hi.integral_prod_left
  · change (Measure.map T ((σ : Measure Ω).prod (μ : Measure X))).real E = _
    rw [measureReal_def, Measure.map_apply hm he, ← measureReal_def, ← integral_indicator_one hy,
      integral_prod _ hi]
    exact integral_congr_ae (Filter.Eventually.of_forall e)

theorem avg_contract (hm : Measurable T) (μ ν : ProbabilityMeasure X) :
    tv (avg σ T μ) (avg σ T ν) ≤ tv μ ν := by
  obtain ⟨E, he, eq⟩ := tv_event (avg σ T μ) (avg σ T ν)
  obtain ⟨hi, ei⟩ := event_avg σ T hm μ he
  obtain ⟨hj, ej⟩ := event_avg σ T hm ν he
  rw [eq, ei, ej, ← integral_sub hi hj, ← integral_const_mul]
  refine (integral_mono ((hi.sub hj).const_mul 2)
    (integrable_const (tv μ ν)) (fun a ↦ event_le μ ν ((hm.comp
      (measurable_prodMk_left (x := a))) he))).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

end Randomization

/-- Contractivity gives control by the changes of *the original*
probability under the two averaging operators. No estimates on its partial
averages are required. -/
theorem telescope (A B : ProbabilityMeasure X → ProbabilityMeasure X)
    (hA : ∀ μ ν, tv (A μ) (A ν) ≤ tv μ ν)
    (hB : ∀ μ ν, tv (B μ) (B ν) ≤ tv μ ν)
    (μ : ProbabilityMeasure X) :
    tv μ (A (B (A μ))) ≤ 2 * tv μ (A μ) + tv μ (B μ) := by
  have h₁ := tv_triangle μ (A μ) (A (B (A μ)))
  have h₂ := hA μ (B (A μ))
  have h₃ := tv_triangle μ (B μ) (B (A μ))
  have h₄ := hB μ (A μ)
  linarith

section ThreeSteps

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  {σ : ProbabilityMeasure Ω} {T : Ω × X → X}

/-- Averages preserve nullity if almost every starting point has zero
chance of entering the event. The exceptional set may have μ-measure zero. -/
lemma avg_null (hm : Measurable T) (μ : ProbabilityMeasure X)
    {E : Set X} (he : MeasurableSet E)
    (hz : ∀ᵐ x ∂(μ : Measure X), (σ : Measure Ω) ((fun a ↦ T (a,x)) ⁻¹' E) = 0) :
    (avg σ T μ : Measure X) E = 0 := by
  change (Measure.map T ((σ : Measure Ω).prod (μ : Measure X))) E = 0
  rw [Measure.map_apply hm he, Measure.prod_apply_symm (hm he)]
  exact (lintegral_congr_ae (g := fun _ ↦ 0) hz).trans (lintegral_zero)

lemma outside_ae (μ : Measure X) {Z : Set X} (h : μ Z = 0) : ∀ᵐ x ∂μ, x ∉ Z := by
  rw [ae_iff]
  simpa

/-- Separate the geometric inputs for the three averages. The first
random motion avoids the exceptional starting points for the second
centre. The second gives an absolutely continuous radial law there. The
third gives zero mass to a volume-null set for all radii outside a
radial null set. -/
theorem three_averages_ac {B : Ω × X → X} {m : Measure X} {ρ : Measure R}
    {r : X → R} {Z : Set X}
    (ha : Measurable T) (hb : Measurable B) (hr : Measurable r) (hz : MeasurableSet Z)
    (avoid : ∀ x, (σ : Measure Ω) ((fun a ↦ T (a,x)) ⁻¹' Z) = 0)
    (radial : ∀ x ∉ Z, Measure.map (fun a ↦ r (B (a,x))) (σ : Measure Ω) ≪ ρ)
    (polar : ∀ E, MeasurableSet E → m E = 0 → ∃ D, MeasurableSet D ∧ ρ D = 0 ∧
      ∀ x, r x ∉ D → (σ : Measure Ω) ((fun a ↦ T (a,x)) ⁻¹' E) = 0)
    (μ : ProbabilityMeasure X) :
    (avg σ T (avg σ B (avg σ T μ)) : Measure X) ≪ m := by
  have hfirst : (avg σ T μ : Measure X) Z = 0 :=
    avg_null ha μ hz (Filter.Eventually.of_forall avoid)
  refine Measure.AbsolutelyContinuous.mk fun E he he0 ↦ ?_
  obtain ⟨D, hd, hd0, hp⟩ := polar E he he0
  have hsecond : (avg σ B (avg σ T μ) : Measure X) (r ⁻¹' D) = 0 := by
    apply avg_null hb _ (hr hd)
    filter_upwards [outside_ae _ hfirst] with x hx
    have h := radial x hx hd0
    have hm : Measurable (fun a ↦ r (B (a,x))) := hr.comp (hb.comp measurable_prodMk_right)
    rw [Measure.map_apply hm hd] at h
    exact h
  exact avg_null ha _ he ((outside_ae _ hsecond).mono fun x hx ↦ hp x hx)

end ThreeSteps

section Gap

variable {G : Type*} [Group G] [MulAction G X] [DecidableEq G]

/-- The single-centre estimate required of the angular average. -/
def OneCentre (A : ProbabilityMeasure X → ProbabilityMeasure X)
    (Q : Finset G) (κ : ℝ) : Prop :=
  ∀ μ : ProbabilityMeasure X,
    tv μ (A μ) ≤ 2 / κ^2 * ∑ g ∈ Q, tv μ (μ.map (g • ·))

/-- The loss is independent of the distance between centres. This proof
uses total variation rather than a substitute metric. -/
theorem two_centres_gap {A B : ProbabilityMeasure X → ProbabilityMeasure X}
    {Q R : Finset G} {κ : ℝ} {m : Measure X}
    (hκ : 0 < κ) (hn : Q.Nonempty) (hc : R.card = Q.card)
    (ha : ∀ μ ν, tv (A μ) (A ν) ≤ tv μ ν)
    (hb : ∀ μ ν, tv (B μ) (B ν) ≤ tv μ ν)
    (hQ : OneCentre A Q κ) (hR : OneCentre B R κ)
    (hac : ∀ μ, (A (B (A μ)) : Measure X) ≪ m)
    (K : Set X) : TvGap (Q ∪ R) K m (κ^2 / (3 * Q.card)) := by
  intro ν hν hs _
  let μ : ProbabilityMeasure X := ⟨ν, hν⟩
  have hsing : (μ : Measure X) ⟂ₘ (A (B (A μ)) : Measure X) :=
    hs.mono_ac Measure.AbsolutelyContinuous.rfl (hac μ)
  have htwo := (tv_singular μ _ hsing).trans (telescope A B ha hb μ)
  let η := κ^2 / (3 * Q.card)
  have hn' := Finset.card_pos.mpr hn
  have hh : (Q.card : ℝ) ≠ 0 := by positivity
  have hr : R.Nonempty := Finset.card_pos.mp (hc.symm ▸ hn')
  by_contra hsmall
  have hl (g : G) (hg : g ∈ Q ∪ R) : tv μ (μ.map (g • ·)) < η :=
    lt_of_not_ge (fun h ↦ hsmall ⟨g, hg, h⟩)
  have bound (P : Finset G) (hp : P.Nonempty) (hp' : P ⊆ Q ∪ R)
      (hpc : P.card = Q.card) :
      2 / κ^2 * (∑ g ∈ P, tv μ (μ.map (g • ·))) < 2 / 3 := by
    have hsum := Finset.sum_lt_sum_of_nonempty hp (fun g hg ↦ hl g (hp' hg))
    rw [Finset.sum_const, nsmul_eq_mul, hpc] at hsum
    apply (mul_lt_mul_of_pos_left hsum (show 0 < 2/κ^2 by positivity)).trans_eq
    unfold η
    field_simp
  have hleft := (hQ μ).trans_lt (bound Q hn Finset.subset_union_left rfl)
  have hright := (hR μ).trans_lt (bound R hr Finset.subset_union_right hc)
  linarith

end Gap

/-- A radial cosine law implies absolute continuity of the radius.
Here F may be the square, cosine or hyperbolic cosine. The affine
coefficient must be nonzero, but no lower bound on its size is used. -/
lemma radius_ac {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω}
    {R z : Ω → ℝ} {F : ℝ → ℝ} {u v : ℝ}
    (hr : Measurable R) (hz : Measurable z) (hd : σ.map z ≪ volume)
    (hf : Differentiable ℝ F) (hv : v ≠ 0)
    (law : ∀ ω, F (R ω) = u + v * z ω) : σ.map R ≪ volume := by
  let f : ℝ → ℝ := fun r ↦ (F r - u) / v
  have hf' : Differentiable ℝ f := by
    simp only [f, div_eq_mul_inv]
    exact (hf.sub_const _).mul_const _
  have he (ω) : f (R ω) = z ω := by
    unfold f
    rw [law, add_sub_cancel_left, mul_div_cancel_left₀ _ hv]
  refine Measure.AbsolutelyContinuous.mk fun E hE he0 ↦ ?_
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure ℝ) hf'.differentiableOn he0
  have hZ := hd ((measure_toMeasurable (μ := volume) (f '' E)).trans hn)
  rw [Measure.map_apply hz (measurableSet_toMeasurable _ _)] at hZ
  rw [Measure.map_apply hr hE]
  exact measure_mono_null (fun ω hω ↦ subset_toMeasurable volume (f '' E)
    (show z ω ∈ f '' E from ⟨R ω, hω, he ω⟩)) hZ

section Motion
variable {G : Type*} [Group G] [MulAction G X] [DecidableEq G]
  [MetricSpace X] {o b : X} {Q R : Finset G}

omit [MeasurableSpace X] in
/-- Every additional letter increases distance from o by at most twice
the separation of the centres. -/
theorem word_speed (hiso : ∀ g : G, Isometry (fun x : X ↦ g • x))
    (hq : ∀ g ∈ Q, g • o = o) (hr : ∀ g ∈ R, g • b = b)
    (k : ℕ) {w : G} (hw : w ∈ (insert 1 (Q ∪ R)) ^ k) (x : X) :
    dist o (w • x) ≤ dist o x + 2 * k * dist o b := by
  have hgen (g : G) (hg : g ∈ insert 1 (Q ∪ R)) : dist o (g • o) ≤ 2 * dist o b := by
    rcases Finset.mem_insert.mp hg with rfl|h
    · simp [dist_nonneg]
    rcases Finset.mem_union.mp h with h|h
    · simp [hq g h, dist_nonneg]
    have hd : dist (g • b) (g • o) = dist b o := (hiso g).dist_eq _ _
    rw [hr g h, dist_comm b o] at hd
    exact (dist_triangle o b (g • o)).trans (by rw [hd, two_mul])
  induction k generalizing w with
  | zero =>
    have hw' : w = 1 := by simpa using hw
    simp [hw']
  | succ k ih =>
    rw [pow_succ'] at hw
    obtain ⟨g, hg, v, hv, rfl⟩ := Finset.mem_mul.mp hw
    rw [mul_smul, Nat.cast_succ]
    have hd : dist (g • o) (g • (v • x)) = dist o (v • x) := (hiso g).dist_eq _ _
    exact (dist_triangle o (g • o) _).trans (by rw [hd]; linarith [ih hv, hgen g hg])

end Motion

section Package

variable {G Ω : Type*} [Group G] [MulAction G X] [MetricSpace X] [MeasurableSpace Ω]

/-- Geometric and one-centre inputs for the quantitative estimate.
The parameter Ω carries the probability used to sample random rotations.
The same differential argument applies to all three cosine laws. -/
structure Inputs (G : Type*) [Group G] {X Ω : Type*} [MeasurableSpace X]
    [MetricSpace X] [MulAction G X] [MeasurableSpace Ω]
    (m : Measure X) (o : X) (σ : ProbabilityMeasure Ω) (q : ℕ) (κ r : ℝ) where
  b : X
  dist_eq : dist o b = r
  Q : Finset G
  R : Finset G
  card_Q : Q.card = q
  card_R : R.card = q
  symm_Q : ∀ g ∈ Q, g⁻¹ ∈ Q
  symm_R : ∀ g ∈ R, g⁻¹ ∈ R
  fix_Q : ∀ g ∈ Q, g • o = o
  fix_R : ∀ g ∈ R, g • b = b
  A : Ω × X → X
  B : Ω × X → X
  meas_A : Measurable A
  meas_B : Measurable B
  control_A : OneCentre (avg σ A) Q κ
  control_B : OneCentre (avg σ B) R κ
  exceptional : Set X
  meas_exc : MeasurableSet exceptional
  avoid : ∀ x, (σ : Measure Ω) ((fun a ↦ A (a,x)) ⁻¹' exceptional) = 0
  law : ∀ x ∉ exceptional, ∃ (z : Ω → ℝ) (F : ℝ → ℝ) (u v : ℝ),
    Measurable z ∧ (σ : Measure Ω).map z ≪ volume ∧ Differentiable ℝ F ∧ v ≠ 0 ∧
    ∀ a, F (dist o (B (a,x))) = u + v * z a
  polar : ∀ E, MeasurableSet E → m E = 0 → ∃ D : Set ℝ, MeasurableSet D ∧ volume D = 0 ∧
    ∀ x, dist o x ∉ D → (σ : Measure Ω) ((fun a ↦ A (a,x)) ⁻¹' E) = 0

variable [DecidableEq G] [OpensMeasurableSpace X]
  {m : Measure X} {o : X} {σ : ProbabilityMeasure Ω} {q : ℕ} {κ r : ℝ}

theorem Inputs.gap (d : Inputs G m o σ q κ r) (hq : 0 < q) (hκ : 0 < κ)
    (K : Set X) : TvGap (d.Q ∪ d.R) K m (κ^2 / (3 * q)) := by
  have hradial (x : X) (hx : x ∉ d.exceptional) :
      (σ : Measure Ω).map (fun a ↦ dist o (d.B (a,x))) ≪ volume := by
    obtain ⟨z,F,u,v,hz,hd,hf,hv,hl⟩ := d.law x hx
    have hmeas : Measurable fun a ↦ dist o (d.B (a,x)) :=
      (show Measurable (dist o) from (continuous_const.dist continuous_id).measurable).comp
        (d.meas_B.comp measurable_prodMk_right)
    exact radius_ac hmeas hz hd hf hv hl
  have hne : d.Q.Nonempty := Finset.card_pos.mp (d.card_Q.trans_gt hq)
  have hac := three_averages_ac d.meas_A d.meas_B
    (show Measurable (dist o) from (continuous_const.dist continuous_id).measurable)
    d.meas_exc d.avoid hradial d.polar
  have result := two_centres_gap hκ hne (d.card_R.trans d.card_Q.symm)
    (avg_contract σ d.A d.meas_A) (avg_contract σ d.B d.meas_B)
    d.control_A d.control_B hac K
  rw [d.card_Q] at result
  exact result

/-- The constants depend only on the size and gap of the two generating
families. In particular the hypotheses make no uniform density bound
as the two centres approach each other. -/
theorem uniform_centres
    (hiso : ∀ g : G, Isometry (fun x : X ↦ g • x)) (hq : 0 < q) (hκ : 0 < κ)
    (data : ∀ r : ℝ, 0 < r → r < 1 → Nonempty (Inputs G m o σ q κ r)) :
    0 < κ^2 / (3 * q) ∧ ∀ r : ℝ, 0 < r → r < 1 →
      ∃ S : Finset G, S.Nonempty ∧ S.card ≤ 2 * q ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧
        (∀ K : Set X, TvGap S K m (κ^2 / (3 * q))) ∧
        ∀ k : ℕ, ∀ w ∈ (insert 1 S)^k, ∀ x : X,
          dist o (w • x) ≤ dist o x + 2 * k * r := by
  refine ⟨by positivity, fun r hr hr' ↦ ?_⟩
  obtain ⟨d⟩ := data r hr hr'
  have hne : d.Q.Nonempty := Finset.card_pos.mp (d.card_Q.trans_gt hq)
  refine ⟨d.Q ∪ d.R, hne.mono Finset.subset_union_left, ?_, ?_, d.gap hq hκ, ?_⟩
  · exact (Finset.card_union_le _ _).trans (by rw [d.card_Q, d.card_R, two_mul])
  · intro g hg
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hg).imp (d.symm_Q g) (d.symm_R g))
  · intro k w hw x
    simpa only [d.dist_eq] using word_speed hiso d.fix_Q d.fix_R k hw x

end Package
end Centres
end BorelEquidecomposition

namespace BorelEquidecomposition.Centres
open Filter
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Closed-set form of the upper bound in the Portmanteau theorem. -/
def Approximates (P : ℕ → ProbabilityMeasure X → ProbabilityMeasure X) : Prop :=
  ∀ μ : ProbabilityMeasure X, ∀ F, IsClosed F → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (P n μ : Measure X).real F ≤ (μ : Measure X).real F + ε

/-- Total variation is lower semicontinuous under simultaneous weak
approximation. The two outer estimates use the closed complement of an
open neighbourhood and the closure of that same neighbourhood. -/
theorem tv_limit_le {P : ℕ → ProbabilityMeasure X → ProbabilityMeasure X}
    (hap : Approximates P) (μ ν : ProbabilityMeasure X) {c : ℝ}
    (h : ∀ n, tv (P n μ) (P n ν) ≤ c) : tv μ ν ≤ c := by
  obtain ⟨A,hA,he⟩ := tv_event μ ν
  by_contra! hn
  let δ := (tv μ ν - c) / 10
  have hd : 0 < δ := by unfold δ; linarith
  let ε := ENNReal.ofReal δ
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
  have hε' : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have er : ε.toReal = δ := ENNReal.toReal_ofReal hd.le
  obtain ⟨K,hka,hk,hμ⟩ := hA.exists_isClosed_lt_add (measure_ne_top (μ : Measure X) A) hε
  obtain ⟨U,hau,hu,hν⟩ := A.exists_isOpen_lt_add (measure_ne_top (ν : Measure X) A) hε
  have hμ' : (μ : Measure X).real A < (μ : Measure X).real K + δ := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ A)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ K, hε'⟩)).mpr hμ
    rwa [ENNReal.toReal_add (measure_ne_top _ K) hε', er] at ht
  have hν' : (ν : Measure X).real U < (ν : Measure X).real A + δ := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ U)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ A, hε'⟩)).mpr hν
    rwa [ENNReal.toReal_add (measure_ne_top _ A) hε', er] at ht
  obtain ⟨V,hv,hkv,hvu⟩ := normal_exists_closure_subset hk hu (hka.trans hau)
  obtain ⟨n, h₁,h₂⟩ := ((hap μ _ hv.isClosed_compl δ hd).and
    (hap ν _ (isClosed_closure (s := V)) δ hd)).exists
  rw [measureReal_compl hv.measurableSet, measureReal_compl hv.measurableSet,
    probReal_univ,probReal_univ] at h₁
  have h₃ := (event_le (P n μ) (P n ν) hv.measurableSet).trans (h n)
  have h₄ := measureReal_mono (μ := (μ : Measure X)) hkv
  have h₅ := measureReal_mono (μ := (ν : Measure X)) hvu
  have h₆ := measureReal_mono (μ := (P n ν : Measure X)) (subset_closure (s := V))
  unfold δ at *
  linarith

/-- To prove a one-centre estimate, it suffices to establish it for
probabilities with densities and verify equivariant smoothing. -/
theorem oneCentre_of_smoothing {G : Type*} [Group G] [MulAction G X]
    {P : ℕ → ProbabilityMeasure X → ProbabilityMeasure X} {m : Measure X}
    {A : ProbabilityMeasure X → ProbabilityMeasure X} {Q : Finset G} {κ : ℝ}
    (hap : Approximates P) (hac : ∀ n μ, (P n μ : Measure X) ≪ m)
    (hcontract : ∀ n μ ν, tv (P n μ) (P n ν) ≤ tv μ ν)
    (hcomm : ∀ n μ, A (P n μ) = P n (A μ))
    (heq : ∀ n μ, ∀ g ∈ Q, (P n μ).map (g • ·) = P n (μ.map (g • ·)))
    (h : ∀ μ : ProbabilityMeasure X, (μ : Measure X) ≪ m →
      tv μ (A μ) ≤ 2 / κ^2 * ∑ g ∈ Q, tv μ (μ.map (g • ·))) :
    OneCentre A Q κ := by
  intro μ
  refine tv_limit_le hap μ (A μ) fun n ↦ ?_
  rw [← hcomm]
  refine (h _ (hac n μ)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
  intro g hg
  rw [heq n μ g hg]
  exact hcontract n μ _

end BorelEquidecomposition.Centres
