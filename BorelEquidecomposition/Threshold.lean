module

public import BorelEquidecomposition.Separation
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
namespace BorelEquidecomposition

/-!
# Shared-threshold selection

A Borel field on a non-σ-compact null set cannot be defined by choosing
a local witness independently at each point. We select one entire witness
using a common threshold, then average over thresholds. All quantifiers in
the resulting divergence inequality are pointwise.
-/

namespace Threshold

/-- Every threshold for which two profiles disagree belongs to this set.
The half-open convention matches the strict test used to pick indices. -/
def changes (a b : ℕ → ℝ) : Set ℝ :=
  ⋃ j, Ico (min (a j) (b j)) (max (a j) (b j))

lemma agrees {a b : ℕ → ℝ} {t : ℝ} (h : t ∉ changes a b) :
    ∀ j, t < a j ↔ t < b j := by
  intro j
  have hf : t ∉ Ico (min (a j) (b j)) (max (a j) (b j)) :=
    fun ht ↦ h (mem_iUnion.mpr ⟨j, ht⟩)
  exact ⟨fun ha ↦ by
    by_contra hb
    exact hf ⟨(min_le_right _ _).trans (le_of_not_gt hb), ha.trans_le (le_max_left _ _)⟩,
    fun hb ↦ by
    by_contra ha
    exact hf ⟨(min_le_left _ _).trans (le_of_not_gt ha), hb.trans_le (le_max_right _ _)⟩⟩

/-- The real measure of the exceptional thresholds is bounded by the sum
of the edge variation bounds. No independence assumption is needed. -/
lemma changes_bound {a b w : ℕ → ℝ} (hw : Summable w)
    (hd : ∀ j, |a j - b j| ≤ w j) :
    (volume.restrict (Ico (0 : ℝ) 1)).real (changes a b) ≤ ∑' j, w j := by
  have hn : ∀ j, 0 ≤ w j := fun j ↦ (abs_nonneg _).trans (hd j)
  have hvol : volume (changes a b) ≤ ENNReal.ofReal (∑' j, w j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hn hw]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j ↦ ?_)
    rw [Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal (hd j)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((Measure.restrict_apply_le _ _).trans hvol)).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg hn))

local notation "τ" => (volume.restrict (Ico (0 : ℝ) 1))

lemma prob : (τ).real univ = 1 := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ico]
  simp

lemma incoming_bound {a b w : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : Summable w) (hd : ∀ j, |a j - b j| ≤ w j)
    {u v : ℝ → ℝ} (hu : Integrable u τ) (hv : Integrable v τ)
    (hbu : ∀ t, u t ≤ M) (hbv : ∀ t, 0 ≤ v t)
    (heq : ∀ t, (∀ j, t < a j ↔ t < b j) → u t = v t) :
    (∫ t, u t ∂τ) - (∫ t, v t ∂τ) ≤ M * ∑' j, w j := by
  have hm : MeasurableSet (changes a b) := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  rw [← integral_sub hu hv]
  calc
    _ ≤ ∫ t, (changes a b).indicator (fun _ ↦ M) t ∂τ := by
      refine integral_mono (hu.sub hv) ((integrable_const M).indicator hm) (fun t ↦ ?_)
      change u t - v t ≤ _
      by_cases ht : t ∈ changes a b
      · rw [indicator_of_mem ht]
        exact (sub_le_self _ (hbv t)).trans (hbu t)
      · rw [indicator_of_notMem ht, heq t (agrees ht), sub_self]
    _ ≤ _ := by
      rw [integral_indicator_const M hm, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (changes_bound hw hd) hM

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Average the *diagonal* values of a selected field. The incoming
values have to be compared with the off-diagonal ones at the same threshold. -/
theorem average {S : Finset G} {K Y : Set X} {M : ℝ}
    (hM : 0 ≤ M) (hY : MeasurableSet Y) (hi : ∀ g ∈ S, ∀ x ∈ Y, g⁻¹ • x ∈ Y)
    {w : ℕ → ℝ} (hw : Summable w) (hsmall : S.card * (M * ∑' j, w j) ≤ 1 / 2)
    {φ : ℕ → X → ℝ} (hφ : ∀ g ∈ S, ∀ x ∈ K ∩ Y, ∀ j, |φ j x - φ j (g⁻¹ • x)| ≤ w j)
    (c : X × ℝ → G → X → ℝ)
    (hm1 : ∀ g, Measurable fun z : X × ℝ ↦ c z g z.1)
    (hm2 : ∀ x g y, Measurable fun t : ℝ ↦ c (x, t) g y)
    (hb : ∀ z g y, c z g y ∈ Icc 0 M)
    (heq : ∀ x y t, (∀ j, t < φ j x ↔ t < φ j y) → c (x, t) = c (y, t))
    (hdiv : ∀ x ∈ K ∩ Y, ∀ t ∈ Ico (0 : ℝ) 1,
        1 ≤ ∑ g ∈ S, (c (x, t) g x - c (x, t) g (g⁻¹ • x))) :
    ∃ H : G → X → ℝ, (∀ g, Measurable (H g)) ∧ (∀ g x, H g x ∈ Icc 0 (2*M)) ∧
      (∀ g x, x ∉ Y → H g x = 0) ∧
      ∀ x ∈ K ∩ Y, 1 ≤ ∑ g ∈ S, (H g x - H g (g⁻¹ • x)) := by
  let A (x : X) (g : G) (y : X) := ∫ t, c (x,t) g y ∂τ
  have hint (x : X) (g : G) (y : X) : Integrable (fun t ↦ c (x,t) g y) τ := by
    refine Integrable.of_bound (hm2 x g y).aestronglyMeasurable M (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb (x,t) g y).1]
    exact (hb (x,t) g y).2
  refine ⟨fun g ↦ Y.indicator (fun x ↦ 2 * A x g x), ?_, ?_, ?_, ?_⟩
  · intro g
    have hme : Measurable (fun x ↦ A x g x) :=
      ((hm1 g).stronglyMeasurable.integral_prod_right' (ν := τ)).measurable
    exact (measurable_const.mul hme).indicator hY
  · intro g x
    dsimp only
    by_cases hx : x ∈ Y
    · rw [indicator_of_mem hx]
      constructor
      · exact mul_nonneg (by norm_num) (integral_nonneg fun t ↦ (hb (x,t) g x).1)
      · apply mul_le_mul_of_nonneg_left _ (show (0 : ℝ) ≤ 2 by norm_num)
        calc
          _ ≤ ∫ _t, M ∂τ := integral_mono (hint x g x) (integrable_const M)
                                 (fun t ↦ (hb (x,t) g x).2)
          _ = M := by rw [integral_const, prob, one_smul]
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, mul_nonneg (by norm_num) hM⟩
  · exact fun _ _ hx ↦ indicator_of_notMem hx _
  · intro x hx
    let d (g : G) (t : ℝ) := c (x,t) g x - c (x,t) g (g⁻¹ • x)
    have hd (g : G) : Integrable (d g) τ := (hint x g x).sub (hint x g _)
    have hd' : 1 ≤ ∑ g ∈ S, (A x g x - A x g (g⁻¹ • x)) := by
      calc
        (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂τ := by rw [integral_const, prob, one_smul]
        _ ≤ ∫ t, ∑ g ∈ S, d g t ∂τ := by
          refine integral_mono_ae (integrable_const _) (integrable_finsetSum S (fun g _ ↦ hd g)) ?_
          exact (ae_restrict_mem measurableSet_Ico).mono (fun t ht ↦ hdiv x hx t ht)
        _ = _ := by
          rw [integral_finsetSum S (fun g _ ↦ hd g)]
          exact Finset.sum_congr rfl (fun g _ ↦ integral_sub (hint x g x) (hint x g _))
    have hdiff : (∑ g ∈ S, (A x g x - A x g (g⁻¹ • x))) -
        S.card * (M * ∑' j, w j) ≤
        ∑ g ∈ S, (A x g x - A (g⁻¹ • x) g (g⁻¹ • x)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro g hg
      let y := g⁻¹ • x
      have he : A y g y - A x g y ≤ M * ∑' j, w j :=
        incoming_bound hM hw (hφ g hg x hx) (hint y g y) (hint x g y)
          (fun t ↦ (hb (y,t) g y).2) (fun t ↦ (hb (x,t) g y).1)
          (fun t ht ↦ by rw [heq x y t ht])
      change A x g x - A x g y - _ ≤ A x g x - A y g y
      linarith
    apply le_trans _ (show 2 * (∑ g ∈ S, (A x g x - A (g⁻¹ • x) g (g⁻¹ • x))) ≤ _ from ?_)
    · linarith
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      dsimp only
      rw [indicator_of_mem hx.2, indicator_of_mem (hi g hg x hx.2), mul_sub]

/-- Finite tests certify an open property on a compact set. The
intersection over an infinite sequence may be a compact null set even
when no individual finite intersection is null. -/
lemma finite_certificate [TopologicalSpace X] {m : Measure X} {K : Set X}
    (hK : IsCompact K) {E : ℕ → Set X} (hc : ∀ j, IsClosed (E j))
    (ht : Tendsto (fun j ↦ m (E j)) atTop (𝓝 0))
    {Good : Set X → Prop}
    (hgood : ∀ Z ⊆ K, IsCompact Z → m Z = 0 → ∃ V, IsOpen V ∧ Z ⊆ V ∧ Good V)
    {I : Set ℕ} (hI : I.Infinite) :
    ∃ J : Finset ℕ, (↑J : Set ℕ) ⊆ I ∧
       ∃ V, Good V ∧ (∀ x ∈ K, (∀ j ∈ J, x ∈ E j) → x ∈ V) := by
  let Z := K ∩ ⋂ j ∈ I, E j
  have hZ : IsCompact Z := hK.inter_right (isClosed_biInter (fun j _ ↦ hc j))
  have hm : m Z = 0 := by
    apply le_bot_iff.mp
    apply ge_of_tendsto_of_frequently ht
    intro hne
    obtain ⟨n, hn⟩ := eventually_atTop.1 hne
    obtain ⟨j, hj, hj'⟩ := hI.exists_gt n
    exact hn j hj'.le (measure_mono (fun x hx ↦ mem_iInter₂.mp hx.2 j hj))
  obtain ⟨V, hV, hz, hv⟩ := hgood Z inter_subset_left hZ hm
  have hcover : K \ V ⊆ ⋃ j ∈ I, (E j)ᶜ := by
    intro x hx
    by_contra hn
    exact hx.2 (hz ⟨hx.1, mem_iInter₂.mpr fun j hj ↦ by
      by_contra hh
      exact hn (mem_iUnion₂.mpr ⟨j, hj, hh⟩)⟩)
  obtain ⟨s, hs, hsfin, hsub⟩ := (hK.diff hV).elim_finite_subcover_image
    (c := fun j ↦ (E j)ᶜ) (fun j _ ↦ (hc j).isOpen_compl) hcover
  refine ⟨hsfin.toFinset, by simpa, V, hv, fun x hx he ↦ ?_⟩
  by_contra hn
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hsub ⟨hx, hn⟩)
  exact hj' (he j (hsfin.mem_toFinset.mpr hj))

/-- Countable choice driven *only* by the threshold profile. The fallback
is used just when no finite certificate exists. -/
lemma select {φ : ℕ → X → ℝ} (hm : ∀ j, Measurable (φ j))
    (Good : Finset ℕ → Prop) :
    ∃ r : X × ℝ → Finset ℕ,
    (∀ x y t, (∀ j, t < φ j x ↔ t < φ j y) → r (x,t) = r (y,t)) ∧
    (∀ (f : Finset ℕ → X × ℝ → ℝ), (∀ J, Measurable (f J)) →
       Measurable (fun z ↦ f (r z) z)) ∧
    (∀ z : X × ℝ, (∃ J, Good J ∧ ∀ j ∈ J, z.2 < φ j z.1) →
       Good (r z) ∧ ∀ j ∈ r z, z.2 < φ j z.1) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  let test (z : X × ℝ) (n : ℕ) := Good (e n) ∧ ∀ j ∈ e n, z.2 < φ j z.1
  let pass (z : X × ℝ) (n : ℕ) := test z n ∨ ¬∃ k, test z k
  have ht (n : ℕ) : MeasurableSet {z | test z n} := by
    have hh (j : ℕ) : MeasurableSet {z : X × ℝ | z.2 < φ j z.1} :=
      measurableSet_lt measurable_snd ((hm j).comp measurable_fst)
    have ht' : {z | test z n} = {z : X × ℝ | Good (e n)} ∩
        ⋂ j ∈ (e n : Set ℕ), {z : X × ℝ | z.2 < φ j z.1} := by
      ext z
      simp [test]
    rw [ht']
    exact (MeasurableSet.const _).inter
      (MeasurableSet.biInter (e n).countable_toSet (fun j _ ↦ hh j))
  have hm' (n : ℕ) : MeasurableSet {z | pass z n} := by
    have heq : {z | pass z n} = {z | test z n} ∪ (⋃ k, {z | test z k})ᶜ := by
      ext z
      simp [pass]
    rw [heq]
    exact (ht n).union (MeasurableSet.iUnion ht).compl
  have hp (z) : ∃ n, pass z n := by
    by_cases h : ∃ n, test z n
    · exact h.imp fun _ hn ↦ Or.inl hn
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun z ↦ e (Nat.find (hp z)), ?_, ?_, ?_⟩
  · intro x y t h
    have htest : test (x,t) = test (y,t) := by
      funext n
      simp only [test, h]
    exact congrArg e (Nat.find_congr' (hp := hp (x,t)) (hq := hp (y,t))
      (fun {n} ↦ by simp only [pass, htest]))
  · intro f hf
    exact Measurable.find (f := fun n ↦ f (e n))
      (p := fun n z ↦ pass z n) (fun n ↦ hf (e n)) hm' hp
  · rintro z ⟨J, hj⟩
    obtain ⟨n, rfl⟩ := he J
    exact (Nat.find_spec (hp z)).resolve_right (fun h ↦ h ⟨n, hj⟩)

end Threshold

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [ContinuousConstSMul G X]

/-- The shared-threshold step of the local divergence lemma. The inputs
are the compact-null separation conclusion, the compact covers and
their slowly varying cutoffs. There is no σ-compactness hypothesis on Y.
The action need not preserve K. The output bound is 8/η for M = 4/η. -/
theorem threshold_field {S : Finset G} {K Y : Set X} {m : Measure X} {M : ℝ}
    (hM : 0 ≤ M) (hK : IsCompact K) (hY : MeasurableSet Y)
    (hi : ∀ g ∈ S, ∀ x ∈ Y, g⁻¹ • x ∈ Y)
    (hcompact : ∀ Z ⊆ K, IsCompact Z → m Z = 0 →
       ∃ b : G → X → ℝ, (∀ g, Continuous (b g)) ∧
        (∀ g x, b g x ∈ Icc 0 M) ∧
          ∀ x ∈ Z, 1 < ∑ g ∈ S, (b g x - b g (g⁻¹ • x)))
    {E : ℕ → Set X} (hc : ∀ j, IsClosed (E j))
    (ht : Tendsto (fun j ↦ m (E j)) atTop (𝓝 0))
    {w : ℕ → ℝ} (hw : Summable w) (hsmall : S.card * (M * ∑' j, w j) ≤ 1 / 2)
    {φ : ℕ → X → ℝ} (hm : ∀ j, Measurable (φ j))
    (hsupp : ∀ j x, 0 < φ j x → x ∈ E j)
    (hfreq : ∀ x ∈ K ∩ Y, {j | φ j x = 1}.Infinite)
    (hφ : ∀ g ∈ S, ∀ x ∈ K ∩ Y, ∀ j, |φ j x - φ j (g⁻¹ • x)| ≤ w j) :
    ∃ H : G → X → ℝ, (∀ g, Measurable (H g)) ∧ (∀ g x, H g x ∈ Icc 0 (2*M)) ∧
      (∀ g x, x ∉ Y → H g x = 0) ∧
      ∀ x ∈ K ∩ Y, 1 ≤ ∑ g ∈ S, (H g x - H g (g⁻¹ • x)) := by
  classical
  let Good (V : Set X) := ∃ b : G → X → ℝ, (∀ g, Continuous (b g)) ∧
        (∀ g x, b g x ∈ Icc 0 M) ∧
          ∀ x ∈ V, 1 < ∑ g ∈ S, (b g x - b g (g⁻¹ • x))
  have hgood : ∀ Z ⊆ K, IsCompact Z → m Z = 0 → ∃ V, IsOpen V ∧ Z ⊆ V ∧ Good V := by
    intro Z hZ hZc hZm
    obtain ⟨b, hb, hb', hb''⟩ := hcompact Z hZ hZc hZm
    let d (x : X) := ∑ g ∈ S, (b g x - b g (g⁻¹ • x))
    have hd : Continuous d := continuous_finsetSum S
      (fun g _ ↦ (hb g).sub ((hb g).comp (continuous_const_smul (g⁻¹))))
    exact ⟨{x | 1 < d x}, isOpen_lt continuous_const hd, fun _ hx ↦ hb'' _ hx,
      b, hb, hb', fun _ hx ↦ hx⟩
  let R (J : Finset ℕ) := {x | x ∈ K ∧ ∀ j ∈ J, x ∈ E j}
  have chooseField (J : Finset ℕ) : ∃ b : G → X → ℝ, (∀ g, Continuous (b g)) ∧
      (∀ g x, b g x ∈ Icc 0 M) ∧
      (Good (R J) → ∀ x ∈ R J, 1 < ∑ g ∈ S, (b g x - b g (g⁻¹ • x))) := by
    by_cases h : Good (R J)
    · obtain ⟨b, hb, hb', hb''⟩ := h
      exact ⟨b, hb, hb', fun _ ↦ hb''⟩
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ _ ↦ ⟨le_rfl, hM⟩,
        fun h' ↦ (h h').elim⟩
  choose b hb hb' hb'' using chooseField
  obtain ⟨r, heq, hmeas, hok⟩ := Threshold.select hm (fun J ↦ Good (R J))
  refine Threshold.average hM hY hi hw hsmall hφ (fun z ↦ b (r z)) ?_ ?_
    (fun z ↦ hb' (r z)) (fun x y t h ↦ congrArg b (heq x y t h)) ?_
  · intro g
    exact hmeas (fun J z ↦ b J g z.1) (fun J ↦ (hb J g).measurable.comp measurable_fst)
  · intro x g y
    exact (hmeas (fun J _ ↦ b J g y) (fun _ ↦ measurable_const)).comp measurable_prodMk_left
  · intro x hx t ht'
    have hI : {j | t < φ j x}.Infinite := by
      apply (hfreq x hx).mono
      intro j hj
      exact ht'.2.trans_eq (Eq.symm hj)
    obtain ⟨J, hj, V, ⟨u, hu, hu', hu''⟩, hV⟩ :=
      Threshold.finite_certificate hK hc ht hgood hI
    have hg : Good (R J) :=
      ⟨u, hu, hu', fun y hy ↦ hu'' y (hV y hy.1 hy.2)⟩
    obtain ⟨hcert, hsel⟩ := hok (x,t) ⟨J, hg, fun j h ↦ hj h⟩
    exact (hb'' _ hcert x
      ⟨hx.1, fun j h ↦ hsupp j x (ht'.1.trans_lt (hsel j h))⟩).le

end BorelEquidecomposition

namespace BorelEquidecomposition.Threshold

section Cover
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {m : Measure X} [m.WeaklyRegular]

/-- A null set has a countable closed cover with any prescribed sequence
of positive error budgets. We use closed bands from an open exhaustion.
The exhaustion also accounts for points missed by inner approximation. -/
lemma closed_cover {Y : Set X} (hY : m Y = 0) {a : ℕ → ℝ≥0∞} (ha : ∀ j, 0 < a j) :
    ∃ D : ℕ → Set X, (∀ j, IsClosed (D j)) ∧ (∀ j, m (D j) ≤ a j) ∧
      ∀ x ∈ Y, ∃ j, x ∈ D j := by
  classical
  obtain ⟨U, hsub, hu, hμ⟩ := Y.exists_isOpen_lt_of_lt _ (hY.trans_lt (ha 0))
  obtain ⟨F, hF, hf, hcover, -⟩ := hu.exists_iUnion_isClosed
  have hopen (j : ℕ) : ∃ V : Set X, IsOpen V ∧ F j ⊆ V ∧ closure V ⊆ U ∧
      m (U \ V) ≤ a (j+1) := by
    obtain ⟨A, hA, hac, ha'⟩ := hu.measurableSet.exists_isClosed_sdiff_lt
      (hμ.trans_le le_top).ne (ha (j+1)).ne'
    obtain ⟨V, hv, hav, hvu⟩ := normal_exists_closure_subset ((hF j).union hac) hu
      (union_subset (hf j) hA)
    exact ⟨V, hv, subset_union_left.trans hav, hvu, le_trans (measure_mono
      (sdiff_subset_sdiff_right (subset_union_right.trans hav))) ha'.le⟩
  choose V hV hfv hvu hmu using hopen
  let D : ℕ → Set X
    | 0 => closure (V 0)
    | j + 1 => closure (V (j+1)) \ V j
  refine ⟨D, fun j ↦ ?_, fun j ↦ ?_, fun x hx ↦ ?_⟩
  · cases j with
    | zero => exact isClosed_closure
    | succ j => exact isClosed_closure.sdiff (hV j)
  · cases j with
    | zero => exact (measure_mono (hvu 0)).trans hμ.le
    | succ j =>
      exact (measure_mono (sdiff_subset_sdiff_left (hvu (j+1)))).trans (hmu j)
  · have hex : ∃ j, x ∈ V j := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ n, F n by rw [hcover]; exact hsub hx)
      exact ⟨j, hfv j hj⟩
    refine ⟨Nat.find hex, ?_⟩
    have h := Nat.find_spec hex
    cases e : Nat.find hex with
    | zero => rw [e] at h; exact subset_closure h
    | succ j =>
      rw [e] at h
      exact ⟨subset_closure h, Nat.find_min hex (show j < Nat.find hex by rw [e]; exact j.lt_succ_self)⟩

/-- Use one closed cover on each of disjoint infinite lists of indices. -/
lemma repeated_cover {Y : Set X} (hY : m Y = 0) {a : ℕ → ℝ≥0∞} (ha : ∀ j, 0 < a j) :
    ∃ D : ℕ → Set X, (∀ j, IsClosed (D j)) ∧ (∀ j, m (D j) ≤ a j) ∧
      ∀ x ∈ Y, {j | x ∈ D j}.Infinite := by
  choose U hc hm hsub using fun i : ℕ ↦
    closed_cover (a := fun n ↦ a (Nat.pair i n)) hY (fun _ ↦ ha _)
  refine ⟨fun j ↦ U (Nat.unpair j).1 (Nat.unpair j).2, fun _ ↦ hc _ _, fun j ↦ ?_, ?_⟩
  · simpa only [Nat.pair_unpair] using hm (Nat.unpair j).1 (Nat.unpair j).2
  · intro x hx
    refine infinite_of_forall_exists_gt fun n ↦ ?_
    obtain ⟨j, hj⟩ := hsub (n+1) x hx
    refine ⟨Nat.pair (n+1) j, ?_, lt_of_lt_of_le n.lt_succ_self (Nat.left_le_pair _ _)⟩
    simpa using hj

end Cover

section Neighbourhoods
variable {G X : Type*} [Group G] [MulAction G X] (S : Finset G) (D : Set X)

/-- Word neighbourhoods in the action graph, including the starting point. -/
def reach : ℕ → Set X
  | 0 => D
  | n + 1 => reach n ∪ ⋃ g ∈ S, (fun x ↦ g • x) ⁻¹' reach n

lemma reach_mono : Monotone (reach S D) :=
  monotone_nat_of_le_succ (fun _ ↦ subset_union_left)

lemma reach_step {g : G} (hg : g ∈ S) (x : X) (n : ℕ)
    (h : g • x ∈ reach S D n) : x ∈ reach S D (n+1) :=
  Or.inr (mem_iUnion₂.mpr ⟨g, hg, h⟩)

lemma reach_closed [TopologicalSpace X] [ContinuousConstSMul G X]
    (hD : IsClosed D) (n : ℕ) : IsClosed (reach S D n) := by
  induction n with
  | zero => exact hD
  | succ n ih =>
    rw [reach]
    exact ih.union (isClosed_biUnion_finset fun g _ ↦ ih.preimage (continuous_const_smul g))

lemma reach_measure [TopologicalSpace X] [ContinuousConstSMul G X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X}
    (hp : ∀ g ∈ S, MeasurePreserving (fun x : X ↦ g • x) m m)
    (hD : IsClosed D) (n : ℕ) : m (reach S D n) ≤ m D * ((S.card : ℝ≥0∞) + 1)^n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    refine (measure_union_le _ _).trans ?_
    have h : m (⋃ g ∈ S, (fun x : X ↦ g • x) ⁻¹' reach S D n)
        ≤ S.card * m (reach S D n) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun g hg ↦
        ((hp g hg).measure_preimage (reach_closed S D hD n).measurableSet.nullMeasurableSet).le
    calc
      _ ≤ m (reach S D n) + S.card * m (reach S D n) := add_le_add_right h _
      _ = m (reach S D n) * ((S.card : ℝ≥0∞) + 1) := by rw [mul_add, mul_one, mul_comm, add_comm]
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact mul_le_mul_left ih _

def hit (n : ℕ) (x : X) : ℝ := (reach S D n).indicator (fun _ ↦ (1 : ℝ)) x

def cutoff (L : ℕ) (x : X) : ℝ := (∑ i ∈ Finset.range L, hit S D i x) / L

lemma cutoff_measurable [TopologicalSpace X] [ContinuousConstSMul G X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hD : IsClosed D) (L : ℕ) : Measurable (cutoff S D L) :=
  (Finset.measurable_fun_sum (Finset.range L) (f := hit S D)
    (fun i _ ↦ measurable_const.indicator (reach_closed _ _ hD i).measurableSet)).div_const _

lemma cutoff_pos {L : ℕ} {x : X} (h : 0 < cutoff S D L x) : x ∈ reach S D L := by
  by_contra hn
  have hz : ∀ i ∈ Finset.range L, hit S D i x = 0 := by
    intro i hi
    exact indicator_of_notMem (fun h' ↦ hn (reach_mono S D (Finset.mem_range.mp hi).le h')) _
  simp [cutoff, Finset.sum_eq_zero hz] at h

lemma cutoff_one {L : ℕ} (hL : 0 < L) {x : X} (hx : x ∈ D) : cutoff S D L x = 1 := by
  have he : ∀ i ∈ Finset.range L, hit S D i x = 1 := by
    intro i _
    exact indicator_of_mem (reach_mono S D (Nat.zero_le i) hx) _
  unfold cutoff
  rw [Finset.sum_congr rfl he]
  simp [hL.ne']

lemma hit_sum_le {g : G} (hg : g ∈ S) (x : X) (L : ℕ) :
    (∑ i ∈ Finset.range L, hit S D i (g • x)) ≤ (∑ i ∈ Finset.range L, hit S D i x) + 1 := by
  have hn : ∀ n, hit S D n x ∈ Icc 0 1 := by
    intro n
    by_cases hx : x ∈ reach S D n <;> simp [hit, hx]
  have hle : (∑ i ∈ Finset.range L, hit S D i (g • x)) ≤
      ∑ i ∈ Finset.range L, hit S D (i+1) x := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : g • x ∈ reach S D i
    · simp [hit, h, reach_step S D hg x i h]
    · unfold hit
      rw [indicator_of_notMem h]
      exact (hn (i+1)).1
  have hshift : (∑ i ∈ Finset.range L, hit S D (i+1) x) + hit S D 0 x =
      (∑ i ∈ Finset.range L, hit S D i x) + hit S D L x := by
    exact (Finset.sum_range_succ' (fun i ↦ hit S D i x) L).symm.trans
      (Finset.sum_range_succ (fun i ↦ hit S D i x) L)
  linarith [(hn 0).1, (hn L).2]

lemma cutoff_edge (hs : ∀ g ∈ S, g⁻¹ ∈ S) {g : G} (hg : g ∈ S) (x : X) (L : ℕ) :
    |cutoff S D L x - cutoff S D L (g⁻¹ • x)| ≤ 1 / L := by
  have h₁ := hit_sum_le S D (hs g hg) x L
  have h₂ := hit_sum_le S D hg (g⁻¹ • x) L
  simp only [smul_inv_smul] at h₂
  unfold cutoff
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (Nat.cast_nonneg _)
  · linarith
  · linarith

end Neighbourhoods

/-- Pay for all incoming edges with a single summable sequence. -/
lemma budgets (A : ℝ) (hA : 0 ≤ A) :
    ∃ w : ℕ → ℝ, Summable w ∧ A * (∑' j, w j) ≤ 1/2 ∧ ∀ j, 0 < w j := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hs := summable_geometric_of_lt_one hr.le hr'
  let c := 1 / (4 * (A+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun j ↦ c * r^j, hs.mul_left _, ?_, fun j ↦ mul_pos hc (pow_pos hr _)⟩
  rw [hs.tsum_mul_left c, tsum_geometric_of_lt_one hr.le hr']
  have e : (1-r)⁻¹ = 2 := by norm_num [r]
  rw [e]
  calc
    _ = (2*A) / (4*(A+1)) := by unfold c; ring
    _ ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith

end BorelEquidecomposition.Threshold

namespace BorelEquidecomposition
open Threshold

/-- From continuous fields on compact null sets to a pointwise Borel
field on an arbitrary invariant Borel null set. The only analytic input
left from the local divergence lemma is compact-null separation. -/
theorem borel_field_of_compact {G X : Type*} [Group G] [MulAction G X]
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ContinuousConstSMul G X]
    {S : Finset G} {K Y : Set X} {m : Measure X} [m.WeaklyRegular] {M : ℝ}
    (hM : 0 ≤ M) (hK : IsCompact K) (hY : MeasurableSet Y) (hnull : m Y = 0)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hp : ∀ g ∈ S, MeasurePreserving (fun x : X ↦ g • x) m m)
    (hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y)
    (hcompact : ∀ Z ⊆ K, IsCompact Z → m Z = 0 →
       ∃ b : G → X → ℝ, (∀ g, Continuous (b g)) ∧
        (∀ g x, b g x ∈ Icc 0 M) ∧
          ∀ x ∈ Z, 1 < ∑ g ∈ S, (b g x - b g (g⁻¹ • x))) :
    ∃ H : G → X → ℝ, (∀ g, Measurable (H g)) ∧ (∀ g x, H g x ∈ Icc 0 (2*M)) ∧
      (∀ g x, x ∉ Y → H g x = 0) ∧
      ∀ x ∈ K ∩ Y, 1 ≤ ∑ g ∈ S, (H g x - H g (g⁻¹ • x)) := by
  obtain ⟨w, hw, hsmall, hpos⟩ := budgets (S.card * M) (by positivity)
  rw [mul_assoc] at hsmall
  choose N hn using fun j ↦ exists_nat_one_div_lt (hpos j)
  let L (j : ℕ) := N j + 1
  let r (j : ℕ) := ENNReal.ofReal ((1/2 : ℝ)^j)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  let B (j : ℕ) := ((S.card : ℝ≥0∞) + 1)^(L j)
  have hB (j : ℕ) : B j ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  obtain ⟨D, hD, hμ, hfreq⟩ := repeated_cover (a := fun j ↦ r j / B j) hnull
    (fun j ↦ ENNReal.div_pos (hr j).ne' (hB j))
  let E (j : ℕ) := reach S (D j) (L j)
  have hE (j : ℕ) : m (E j) ≤ r j := by
    refine (reach_measure S (D j) hp (hD j) (L j)).trans ?_
    exact (ENNReal.le_div_iff_mul_le (Or.inr (hr j).ne') (Or.inl (hB j))).mp (hμ j)
  have hlim : Tendsto (fun j ↦ m (E j)) atTop (𝓝 0) := by
    have hr' : Tendsto r atTop (𝓝 0) := by
      simpa [r] using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
          (show (1/2 : ℝ) < 1 by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr' (fun _ ↦ bot_le) hE
  refine threshold_field hM hK hY (fun g hg ↦ hi _ (hs g hg)) hcompact
    (fun j ↦ reach_closed S (D j) (hD j) (L j)) hlim hw hsmall
    (fun j ↦ cutoff_measurable S (D j) (hD j) (L j))
    (fun j _ ↦ cutoff_pos S (D j)) ?_ ?_
  · intro x hx
    exact (hfreq x hx.2).mono fun j hj ↦ cutoff_one S (D j) (Nat.succ_pos (N j)) hj
  · intro g hg x _ j
    apply (cutoff_edge S (D j) hs hg x (L j)).trans
    simpa [L] using (hn j).le

end BorelEquidecomposition

namespace BorelEquidecomposition

/-- Pointwise local divergence from a displacement gap tested by continuous
functions on compactly supported singular probabilities. -/
theorem local_divergence {G X : Type*} [Group G] [MulAction G X]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {S : Finset G} {K Y : Set X} {m : Measure X} [m.WeaklyRegular] {η : ℝ}
    (hη : 0 < η) (hK : IsCompact K) (hY : MeasurableSet Y) (hnull : m Y = 0)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hp : ∀ g ∈ S, MeasurePreserving (fun x : X ↦ g • x) m m)
    (hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y)
    (gap : ∀ Z ⊆ K, IsCompact Z → m Z = 0 → TestGap S Z η) :
    ∃ H : G → X → ℝ, (∀ g, Measurable (H g)) ∧ (∀ g x, H g x ∈ Icc 0 (2*(4/η))) ∧
      (∀ g x, x ∉ Y → H g x = 0) ∧
      ∀ x ∈ K ∩ Y, 1 ≤ ∑ g ∈ S, (H g x - H g (g⁻¹ • x)) :=
  borel_field_of_compact (by positivity) hK hY hnull hs hp hi
    (fun Z hZ hc hz ↦ continuous_field_of_gap hη hc (gap Z hZ hc hz))

end BorelEquidecomposition
