module

public import BorelEquidecomposition.AngularLiftBase

/-!
# The radial lift of spherical displacement

Given a compact set inside an open one, take shells thinner than half the
separating distance. In each shell a *single* angular event contains all
directions of the compact set and sends the whole shell into the open set
under resampling. This suffices for the full TV bound by regularity.
-/

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal Classical

namespace BorelEquidecomposition.Angular
open Centres

namespace Lift

variable {a : E} {μ : ProbabilityMeasure E} {C U : Set E} {Q : Finset Rot} {c : ℝ}

lemma shell (h : ∀ ν : ProbabilityMeasure Ω, tv ν σ ≤ c * ∑ g ∈ Q, tv ν (ν.map (g • ·)))
    (hu : IsOpen U) {δ : ℝ} (ht : thickening δ C ⊆ U) {r : ℝ} {R : Set ℝ}
    (hr : MeasurableSet R) (hz : 0 ∉ R) (hs : R ⊆ ball r (δ/2)) :
    Good a μ C U Q c (dist a ⁻¹' R) := by
  let B := dist a ⁻¹' R
  let D : Set Ω := (fun ω : Ω => a + r • (ω:E)) ⁻¹' thickening (δ/2) C
  have hd : MeasurableSet D :=
    (show Continuous (fun ω : Ω => a + r • (ω:E)) by fun_prop).measurable
      isOpen_thickening.measurableSet
  have hb : MeasurableSet B := (measurable_const.dist measurable_id) hr
  obtain ⟨ν, law⟩ := exists_law a μ B
  have hi : (μ : Measure E).real (C ∩ B) ≤
      (μ : Measure E).real B * (ν : Measure Ω).real D := by
    rw [law D hd]
    refine measureReal_mono ?_
    intro x hx
    refine ⟨?_, hx.2⟩
    change a + r • (direction a x : E) ∈ thickening (δ/2) C
    refine mem_thickening_iff.mpr ⟨x, hx.1, ?_⟩
    have e := ray_dist a r (dist a x) (direction a x)
    rw [recon, dist_comm r] at e
    exact e.trans_lt (mem_ball.mp (hs hx.2))
  have lo : (μ : Measure E).real B * (σ : Measure Ω).real D ≤
      (avg σ (resample a) μ : Measure E).real (U ∩ B) := by
    refine avg_lower a μ (hu.measurableSet.inter hb) ?_
    intro ω hω x hx
    obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.mp (show a + r • (ω:E) ∈ thickening (δ/2) C from hω)
    refine ⟨ht ?_, ?_⟩
    · change a + dist a x • (ω:E) ∈ thickening δ C
      refine mem_thickening_iff.mpr ⟨y, hy, ?_⟩
      apply lt_of_le_of_lt (dist_triangle _ (a + r • (ω:E)) _)
      rw [ray_dist]
      linarith only [hdist, mem_ball.mp (hs hx)]
    · change dist a (a + dist a x • (ω:E)) ∈ R
      rw [radius a dist_nonneg]
      exact hx
  choose F hm hf heq using local_witness a μ R hr hz ν law
  refine ⟨F, fun g => ⟨hm g, hf g⟩, ?_⟩
  calc
    _ ≤ (μ : Measure E).real B * (2 * ((ν : Measure Ω).real D - (σ : Measure Ω).real D)) := by
      rw [mul_left_comm, mul_sub ((μ : Measure E).real B)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hi lo) (show (0:ℝ) ≤ 2 by norm_num)
    _ ≤ (μ : Measure E).real B * (c * ∑ g ∈ Q, tv ν (ν.map (g • ·))) :=
      mul_le_mul_of_nonneg_left ((event_le ν σ hd).trans (h ν)) measureReal_nonneg
    _ = _ := by
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg (c * ·) (Finset.sum_congr rfl fun g _ => heq g)

lemma centre (hu : MeasurableSet U) (hcu : C ⊆ U) : Good a μ C U Q c {a} := by
  refine ⟨fun _ => ∅, fun _ => ⟨MeasurableSet.empty, empty_subset _⟩, ?_⟩
  have hh := avg_lower a μ (D := univ) (B := C ∩ {a}) (hu.inter (measurableSet_singleton a))
    (fun ω _ x hx => by
      have e : x = a := hx.2
      simpa [resample, e] using (show a ∈ U from hcu (e ▸ hx.1)))
  rw [probReal_univ, mul_one] at hh
  simp only [measureReal_empty, sub_self, mul_zero, Finset.sum_const_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hh)


lemma shells (h : ∀ ν : ProbabilityMeasure Ω, tv ν σ ≤ c * ∑ g ∈ Q, tv ν (ν.map (g • ·)))
    (hc : MeasurableSet C) (hu : IsOpen U) {δ : ℝ} (ht : thickening δ C ⊆ U)
    (T : Finset ℝ) {R : Set ℝ} (hr : MeasurableSet R) (hz : 0 ∉ R)
    (hs : R ⊆ ⋃ r ∈ T, ball r (δ/2)) :
    Good a μ C U Q c (dist a ⁻¹' R) := by
  induction T using Finset.induction_on generalizing R with
  | empty =>
    have e : R = ∅ := by simpa using hs
    rw [e, preimage_empty]
    exact ⟨fun _ => ∅, fun _ => ⟨MeasurableSet.empty, Subset.rfl⟩, by simp⟩
  | @insert r T _ ih =>
    have h₁ : Good a μ C U Q c (dist a ⁻¹' (R ∩ ball r (δ/2))) :=
      shell h hu ht (hr.inter isOpen_ball.measurableSet) (fun h0 => hz h0.1)
        inter_subset_right
    have h₂ : Good a μ C U Q c (dist a ⁻¹' (R \ ball r (δ/2))) := by
      apply ih (hr.diff isOpen_ball.measurableSet) (fun h0 => hz h0.1)
      intro x hx
      obtain ⟨s, hs', hx'⟩ := mem_iUnion₂.mp (hs hx.1)
      rcases Finset.mem_insert.mp hs' with rfl | hs''
      · exact (hx.2 hx').elim
      exact mem_iUnion₂.mpr ⟨s, hs'', hx'⟩
    have he := h₁.union hc hu.measurableSet
      ((show Measurable (dist a) from measurable_const.dist measurable_id)
        (hr.diff isOpen_ball.measurableSet))
      (disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2) h₂
    rwa [← preimage_union, inter_union_sdiff] at he


/-- Compact/open test pairs suffice. The radial projection of the compact set
has a finite cover by short intervals, which we turn into disjoint shells. -/
lemma compact_open (a : E) (μ : ProbabilityMeasure E)
    (h : ∀ ν : ProbabilityMeasure Ω, tv ν σ ≤ c * ∑ g ∈ Q, tv ν (ν.map (g • ·)))
    (hn : 0 ≤ c) (hc : IsCompact C) (hu : IsOpen U) (hcu : C ⊆ U) :
    2 * ((μ : Measure E).real C - (avg σ (resample a) μ : Measure E).real U) ≤
      c * ∑ g ∈ Q, tv μ (μ.map (around a g • ·)) := by
  obtain ⟨δ, hp, ht⟩ := hc.exists_thickening_subset_open hu hcu
  have he : IsCompact (dist a '' C) := hc.image (by fun_prop)
  obtain ⟨T, hs⟩ := he.elim_finite_subcover (fun r => ball r (δ/2))
    (fun _ => isOpen_ball) (fun r _ => mem_iUnion.mpr ⟨r, mem_ball_self (half_pos hp)⟩)
  let R := (dist a '' C) \ {0}
  have hr : MeasurableSet R := he.measurableSet.diff (measurableSet_singleton 0)
  have hz : 0 ∉ R := fun h0 => h0.2 rfl
  have h₁ : Good a μ C U Q c (dist a ⁻¹' R) :=
    shells h hc.measurableSet hu ht T hr hz (fun _ hx => hs hx.1)
  have hd : Disjoint (dist a ⁻¹' R) {a} := by
    apply disjoint_left.mpr
    intro x hx hx'
    change dist a x ∈ R at hx
    rw [show x = a from hx', dist_self] at hx
    exact hz hx
  let B := (dist a ⁻¹' R) ∪ {a}
  have hb : C ⊆ B := by
    intro x hx
    by_cases e : x = a
    · exact Or.inr e
    exact Or.inl ⟨mem_image_of_mem (dist a) hx, dist_ne_zero.mpr (Ne.symm e)⟩
  obtain ⟨F, hf, hineq⟩ := h₁.union hc.measurableSet hu.measurableSet
    (measurableSet_singleton a) hd (centre hu.measurableSet hcu)
  rw [inter_eq_self_of_subset_left hb] at hineq
  refine le_trans ?_ (hineq.trans ?_)
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (measureReal_mono (inter_subset_left (s := U) (t := B))) _)
      (show (0:ℝ) ≤ 2 by norm_num)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ =>
    event_le μ (μ.map (around a g • ·)) (hf g).1) hn


lemma real_lt_of_lt_add {m : Measure E} [IsFiniteMeasure m]
    {A B : Set E} {ε : ℝ} (hε : 0 < ε) (h : m A < m B + ENNReal.ofReal ε) :
    m.real A < m.real B + ε := by
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top m A)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top m B, ENNReal.ofReal_ne_top⟩)).mpr h
  rwa [ENNReal.toReal_add (measure_ne_top m B) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hh

/-- For finite Borel laws on Euclidean space, compact/open event pairs
recover total variation by inner and outer regularity. -/
lemma tv_of_compact_open {ν : ProbabilityMeasure E} {L : ℝ}
    (h : ∀ {C U : Set E}, IsCompact C → IsOpen U → C ⊆ U →
        2 * ((μ : Measure E).real C - (ν : Measure E).real U) ≤ L) :
    tv μ ν ≤ L := by
  obtain ⟨A, ha, hA⟩ := tv_event μ ν
  rw [hA]
  apply le_of_forall_pos_le_add
  intro ε hp
  have hp' : 0 < ε/4 := by positivity
  have hn := (ENNReal.ofReal_pos.mpr hp').ne'
  obtain ⟨C, hca, hc, hi⟩ := ha.exists_isCompact_lt_add (measure_ne_top (μ : Measure E) _) hn
  obtain ⟨U, hcu, hu, ho⟩ := hc.exists_isOpen_lt_add (μ := (ν : Measure E)) hn
  have hle := measureReal_mono (μ := (ν : Measure E)) hca
  linarith only [h hc hu hcu, real_lt_of_lt_add hp' hi, real_lt_of_lt_add hp' ho, hle]

end Lift

/-- The angular estimate lifts, with precisely the same coefficient, to
all probability measures on Euclidean space around every centre. -/
theorem lift_control (a : E) {κ : ℝ} {Q : Finset Rot}
    (h : ∀ ν : ProbabilityMeasure Ω,
      tv ν σ ≤ 2/κ^2 * ∑ g ∈ Q, tv ν (ν.map (g • ·))) :
    OneCentre (avg σ (resample a)) (Q.image (around a)) κ := by
  intro μ
  rw [Finset.sum_image (around_injective a).injOn]
  exact Lift.tv_of_compact_open (fun hc hu hcu =>
    Lift.compact_open a μ h (by positivity) hc hu hcu)

end BorelEquidecomposition.Angular
