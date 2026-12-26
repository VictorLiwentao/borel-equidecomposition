module

public import BorelEquidecomposition.SpinCont
public import BorelEquidecomposition.HarmonicSlice
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Orthogonality of spin matrix coefficients

The reproducing kernel and every simultaneous rotation average are
constant on latitudes about a fixed pole. The zonal subspace in a single
layer has dimension at most one. By transitivity the resulting scalar is
independent of the pole, and taking a trace determines it.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace

namespace BorelEquidecomposition.Angular.Harmonic.Frame

variable {n d : ℕ} (b : Frame n d)

private def repro (x : Ω) : C(Ω,ℝ) := ∑ j, b.v j x • b.v j

private lemma repro_mem (x : Ω) : b.repro x ∈ H n :=
  (H n).sum_mem fun j _ => (H n).smul_mem _ (b.mem j)

private lemma repro_pair (x : Ω) {f : C(Ω,ℝ)} (hf : f ∈ H n) :
    pair f (b.repro x) = f x := by
  conv_rhs => rw [b.total f hf]
  simp [repro,map_sum,ContinuousMap.sum_apply,mul_comm]

private lemma repro_rotate (x y : Ω) (g : K) :
    b.repro (spin g • x) (spin g • y) = b.repro x y := by
  have h : move g (b.repro (spin g • x)) = b.repro x := by
    conv_lhs => rw [b.total _ (move_mem g (b.repro_mem _))]
    unfold repro
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change pair (move g (b.repro (spin g • x))) (b.v j) = _
    rw [move_adj, pair_comm, b.repro_pair _ (move_mem _ (b.mem j)), move_apply, map_inv,
      inv_smul_smul]
  exact congrArg (fun f : C(Ω,ℝ) => f y) h

private lemma repro_ne_zero (i : Fin d) (x : Ω) : b.repro x ≠ 0 := by
  intro h
  have e : b.v i = 0 := by
    ext y
    obtain ⟨g,rfl⟩ := spin_transitive x y
    change move g (b.v i) x = 0
    rw [← b.repro_pair x (move_mem g (b.mem i)), h, map_zero]
  have hh := b.ortho i i
  simp [e] at hh

/-- Coordinatewise integration stays inside the finite-dimensional layer. -/
private def sectionAvg (w : K → ℝ) (v : C(Ω,ℝ)) : C(Ω,ℝ) :=
  ∑ j, (∫ g, w g * pair (move g v) (b.v j) ∂(spinProb : Measure K)) • b.v j

private lemma section_mem (w : K → ℝ) (v : C(Ω,ℝ)) : b.sectionAvg w v ∈ H n :=
  (H n).sum_mem fun j _ => (H n).smul_mem _ (b.mem j)

private lemma section_pair (w : K → ℝ) (v : C(Ω,ℝ)) (j : Fin d) :
    pair (b.sectionAvg w v) (b.v j) =
      ∫ g, w g * pair (move g v) (b.v j) ∂(spinProb : Measure K) := by
  simp [sectionAvg,map_sum,LinearMap.sum_apply,b.ortho]

private lemma section_value {w : K → ℝ} (hw : Continuous w) {v : C(Ω,ℝ)}
    (hv : v ∈ H n) (x : Ω) :
    b.sectionAvg w v x = ∫ g, w g * v (spin g • x) ∂(spinProb : Measure K) := by
  let a := fun (j : Fin d) (g : K) => w g * pair (move g v) (b.v j) * b.v j x
  have hi (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (a j) (spinProb : Measure K) :=
    Zonal.compact_int ((hw.mul (cont_pair_move v (b.v j))).mul continuous_const)
  have he (g : K) : ∑ j, a j g = w g * v (spin g • x) := by
    have h := congrArg (fun f : C(Ω,ℝ) => f x) (b.total _ (move_mem g hv))
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,move_apply] at h
    rw [h,Finset.mul_sum]
    simp only [a,mul_assoc]
  simp only [sectionAvg,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [← show (fun g => ∑ j, a j g) = (fun g => w g * v (spin g • x)) from funext he,
    integral_finsetSum _ hi]
  simp only [a,integral_mul_const]

private def kernel (i k : Fin d) (x : Ω) : C(Ω,ℝ) :=
  b.sectionAvg (fun g => b.v i (spin g • x)) (b.v k)

private lemma kernel_apply (i k : Fin d) (x y : Ω) :
    b.kernel i k x y =
      ∫ g, b.v i (spin g • x) * b.v k (spin g • y) ∂(spinProb : Measure K) :=
  b.section_value ((b.v i).continuous.comp
    (continuous_spin.comp (continuous_id.prodMk continuous_const))) (b.mem k) y

private lemma kernel_rotate (i k : Fin d) (x y : Ω) (g : K) :
    b.kernel i k (spin g • x) (spin g • y) = b.kernel i k x y := by
  rw [b.kernel_apply,b.kernel_apply]
  simpa only [map_mul,mul_smul] using
    integral_mul_right_eq_self (μ := (spinProb : Measure K))
    (fun h => b.v i (spin h • x) * b.v k (spin h • y)) g

private def pole : Ω := point 1 0 0 (by norm_num)

private lemma pole_inner (x : Ω) : ⟪pole.val, x.val⟫_ℝ = z x := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change inner ℝ (1 : ℝ) (x.val 0) + inner ℝ (0 : ℝ) (x.val 1) + inner ℝ (0 : ℝ) (x.val 2) =
    x.val 0
  simp

private lemma at_pole {L : Ω → C(Ω,ℝ)}
    (h : ∀ x y : Ω, ∀ g : K, L (spin g • x) (spin g • y) = L x y) :
    ∀ x y : Ω, z x = z y → L pole x = L pole y := by
  intro x y he
  obtain ⟨g,h₁,h₂⟩ := spin_latitude pole x y (by rw [pole_inner,pole_inner,he])
  have e := h pole x g
  rw [h₁,h₂] at e
  exact e.symm

private lemma kernel_scalar (i k : Fin d) :
    ∃ c : ℝ, ∀ x, b.kernel i k x = c • b.repro x := by
  obtain ⟨a,t,hne,eq⟩ := zonal_dependent (show b.kernel i k pole ∈ H n from b.section_mem _ _)
    (b.repro_mem pole) (at_pole (b.kernel_rotate i k)) (at_pole b.repro_rotate)
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul,zero_add] at eq
    exact b.repro_ne_zero i pole ((smul_eq_zero.mp eq).resolve_left (hne.resolve_left (not_not.mpr hz)))
  refine ⟨-t / a, fun x => ?_⟩
  ext y
  obtain ⟨g,rfl⟩ := spin_transitive pole x
  let w := spin g⁻¹ • y
  have hw : spin g • w = y := by unfold w; rw [map_inv, smul_inv_smul]
  rw [ContinuousMap.smul_apply,smul_eq_mul,← hw,b.kernel_rotate,b.repro_rotate]
  have hh := congrArg (fun f : C(Ω,ℝ) => f w) eq
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.zero_apply,
    smul_eq_mul] at hh
  rw [div_mul_eq_mul_div,eq_div_iff ha]
  linarith

private lemma orthogonal_rows (i k : Fin d) :
    ∃ c : ℝ, ∀ j l : Fin d,
      (∫ g : K, pair (move g (b.v i)) (b.v j) * pair (move g (b.v k)) (b.v l)
        ∂(spinProb : Measure K)) = c * (if j=l then 1 else 0) := by
  obtain ⟨c,hc⟩ := b.kernel_scalar i k
  refine ⟨c,fun j l => ?_⟩
  let w := fun g => pair (move g (b.v k)) (b.v l)
  have hw : Continuous w := cont_pair_move _ _
  have e : b.sectionAvg w (b.v i) = c • b.v l := by
    ext x
    rw [b.section_value hw (b.mem i),ContinuousMap.smul_apply]
    have h := congrArg (fun f => pair f (b.v l)) (hc x)
    change pair (b.sectionAvg _ _) _ = _ at h
    rw [b.section_pair,map_smul,LinearMap.smul_apply,pair_comm _ (b.v l),
      b.repro_pair x (b.mem l)] at h
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)).trans h
  have h := b.section_pair w (b.v i) j
  rw [e,map_smul,LinearMap.smul_apply,smul_eq_mul,pair_comm,b.ortho] at h
  exact (integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)).trans h.symm

private lemma diagonal_sum (i k : Fin d) :
    (∑ j, ∫ g : K, pair (move g (b.v i)) (b.v j) * pair (move g (b.v k)) (b.v j)
      ∂(spinProb : Measure K)) = if i=k then 1 else 0 := by
  let T := fun (j : Fin d) (g : K) =>
    pair (move g (b.v i)) (b.v j) * pair (move g (b.v k)) (b.v j)
  have hi (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (T j) (spinProb : Measure K) :=
    Zonal.compact_int ((cont_pair_move _ _).mul (cont_pair_move _ _))
  have e (g : K) : ∑ j, T j g = pair (b.v i) (b.v k) := by
    rw [← move_pair g, b.parseval (move_mem g (b.mem _))]
    exact Finset.sum_congr rfl fun j _ => by unfold T; rw [pair_comm (move g (b.v k))]
  rw [← integral_finsetSum _ hi]
  simp only [e, integral_const, probReal_univ,one_smul,b.ortho]

/-- Orthogonality of all matrix coefficients in a single harmonic layer. -/
theorem schur (i j k l : Fin d) :
    (∫ g : K, pair (move g (b.v i)) (b.v j) * pair (move g (b.v k)) (b.v l)
      ∂(spinProb : Measure K)) = (if i=k ∧ j=l then 1 / (d:ℝ) else 0) := by
  obtain ⟨c,hc⟩ := b.orthogonal_rows i k
  have h := b.diagonal_sum i k
  simp only [hc, ite_true,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  rw [hc, show c = (if i=k then 1 else 0) / (d : ℝ) from
    (eq_div_iff hd).mpr ((mul_comm _ _).trans h)]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi,hj]

end BorelEquidecomposition.Angular.Harmonic.Frame
