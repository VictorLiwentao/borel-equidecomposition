module

public import BorelEquidecomposition.Absorption
public import BorelEquidecomposition.ThresholdCentres
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A single finite set with a total variation gap suffices. Dilations
scale the generators, and need not themselves be permitted motions. -/
@[expose] public section

open Set MeasureTheory
open scoped Pointwise
namespace BorelEquidecomposition
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction G E] [IsIsometricSMul G E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A consequence of Slutsky, Proposition 6.9 and Theorem 5.8. -/
def FixedGap (G : Type*) [Group G] [MulAction G E] (μ : Measure E) : Prop :=
  ∃ S : Finset G, S.Nonempty ∧ ∃ η : ℝ, 0 < η ∧ TvGap S univ μ η

def Normalizes (G : Type*) [Group G] [MulAction G E] : Prop :=
  ∀ a : ℝ, 0 < a → ∀ g : G, ∃ h : G, ∀ x : E, h • (a • x) = a • (g • x)

variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem scaleGap {a η : ℝ} {S : Finset G} (ha : 0 < a)
    (gap : TvGap S univ μ η) (v : G → G)
    (hv : ∀ g (x : E), v g • (a • x) = a • (g • x))
    {T : Finset G} (ht : ∀ g ∈ S, v g ∈ T) :
    TvGap T univ μ η := by
  intro ν hν hsing _
  let f : E → E := (a⁻¹ • ·)
  have mf : Measurable f := measurable_const_smul _
  let ρ := ν.map f
  have pr : IsProbabilityMeasure ρ := ⟨by simp [ρ, Measure.map_apply mf]⟩
  have hs : ρ ⟂ₘ μ := by
    obtain ⟨Z,hz,hn,hn'⟩ := hsing
    refine ⟨(a • ·) ⁻¹' Z,hz.preimage (measurable_const_smul a),?_,?_⟩
    · unfold ρ
      rw [Measure.map_apply mf (hz.preimage (measurable_const_smul a))]
      simpa only [preimage_preimage, f, smul_inv_smul₀ ha.ne', preimage_id'] using hn
    · rw [← preimage_compl,Measure.addHaar_preimage_smul μ ha.ne', hn',mul_zero]
  obtain ⟨g,hg,hd⟩ := gap ρ hs (by simp)
  obtain ⟨A,hA,he⟩ := Separation.tv_witness ρ (ρ.map (g • ·))
  refine ⟨v g, ht g hg, ?_⟩
  have inv (x : E) : g • f x = f (v g • x) := by
    have e := hv g (a⁻¹ • x)
    rw [smul_inv_smul₀ ha.ne'] at e
    simp only [f,e,inv_smul_smul₀ ha.ne']
  have eq : (ρ.map (g • ·)).real A = (ν.map (v g • ·)).real (f ⁻¹' A) := by
    simp only [measureReal_def,ρ,Measure.map_apply (measurable_const_smul g) hA,
      Measure.map_apply mf (hA.preimage (measurable_const_smul g)),
      Measure.map_apply (measurable_const_smul (v g)) (hA.preimage mf),
      preimage_preimage,inv]
  have eq' : ρ.real A = ν.real (f ⁻¹' A) := by
    simp only [measureReal_def,ρ,Measure.map_apply mf hA]
  rw [he,eq,eq'] at hd
  exact hd.trans (Centres.event_le ⟨ν,hν⟩ ⟨ν.map (v g • ·),inferInstance⟩ (hA.preimage mf))

/-- Conjugate one fixed system of motions by a small homothety. Passing to
the symmetric closure costs a factor of at most two in the generator count. -/
theorem FixedGap.small (hg : FixedGap G μ) (hn : Normalizes (E := E) G) :
    SmallGap G μ := by
  classical
  obtain ⟨S,hs,η,hη,gap⟩ := hg
  let b (g : G) := dist (g • (0:E)) 0
  let M := S.sup' hs b
  have hM : 0 ≤ M := by
    obtain ⟨g,hg⟩ := hs
    exact dist_nonneg.trans (Finset.le_sup' b hg)
  refine ⟨S.card + S.card,η,hη,?_⟩
  intro r hr _
  let a := r / (M+1)
  have ha : 0 < a := by unfold a; positivity
  choose v hv using hn a ha
  let T := S.image v
  have hvT : ∀ g ∈ S, v g ∈ T := fun g h => Finset.mem_image.mpr ⟨g,h,rfl⟩
  have speed : ∀ g ∈ T, b g ≤ r := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hw
    have hv0 : v g • (0:E) = a • (g • (0:E)) := by simpa using hv g 0
    unfold b
    rw [hv0,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    have h : ‖g • (0:E)‖ ≤ M := by
      simpa only [M,b,dist_zero_right] using Finset.le_sup' b hg
    exact (mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right zero_le_one)) ha.le).trans
      (div_mul_cancel₀ r (show M + 1 ≠ 0 by positivity)).le
  refine ⟨T ∪ T⁻¹,(hs.image v).mono Finset.subset_union_left,
    (Finset.card_union_le ..).trans ?_,?_,?_,scaleGap ha gap v hv
      (fun g h => Finset.mem_union_left _ (hvT g h))⟩
  · rw [Finset.card_inv]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  · intro g h
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨g,h,rfl⟩)
    obtain ⟨g,hg,rfl⟩ := Finset.mem_inv.mp h
    rw [inv_inv]
    exact Finset.mem_union_left _ hg
  · intro g h
    rcases Finset.mem_union.mp h with h|h
    · exact speed g h
    obtain ⟨g,hg,rfl⟩ := Finset.mem_inv.mp h
    rw [← dist_smul g,smul_inv_smul,dist_comm]
    exact speed g hg

end BorelEquidecomposition
