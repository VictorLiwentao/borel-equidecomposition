module

public import BorelEquidecomposition.Zonal
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate polynomials on the unit sphere

The degree filtration is stable under every orthogonal map. Its union is a
point-separating real algebra, hence uniformly dense.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped RealInnerProductSpace

namespace BorelEquidecomposition.Angular.Harmonic

def coord (i : Fin 3) : C(Ω,ℝ) := ⟨Zonal.coord i, Zonal.cont_coord i⟩

@[simp] theorem coord_apply (i : Fin 3) (x : Ω) : coord i x = x.val i := rfl

def mono (a b c : ℕ) : C(Ω,ℝ) := coord 0 ^ a * coord 1 ^ b * coord 2 ^ c

@[simp] theorem mono_apply (a b c : ℕ) (x : Ω) :
    mono a b c x = x.val 0 ^ a * x.val 1 ^ b * x.val 2 ^ c := by
  simp [mono]

def P (n : ℕ) : Submodule ℝ C(Ω,ℝ) :=
  Submodule.span ℝ {f | ∃ a b c : ℕ, a + b + c ≤ n ∧ f = mono a b c}

theorem P_mono : Monotone P := by
  intro n m h
  apply Submodule.span_mono
  rintro f ⟨a,b,c,ha,rfl⟩
  exact ⟨a,b,c,ha.trans h,rfl⟩

instance P_finite (n : ℕ) : FiniteDimensional ℝ (P n) := by
  apply FiniteDimensional.span_of_finite
  have h := finite_Iic n
  refine (((h.prod (h.prod h)).image (fun s ↦ mono s.1 s.2.1 s.2.2))).subset ?_
  rintro f ⟨a,b,c,ha,rfl⟩
  exact ⟨(a,b,c), ⟨show a ≤ n by omega, show b ≤ n by omega, show c ≤ n by omega⟩, rfl⟩

theorem mono_mem_P {a b c n : ℕ} (h : a+b+c ≤ n) : mono a b c ∈ P n :=
  Submodule.subset_span ⟨a,b,c,h,rfl⟩

theorem one_mem_P (n : ℕ) : (1 : C(Ω,ℝ)) ∈ P n := by
  simpa [mono] using (mono_mem_P (show 0+0+0 ≤ n by omega))

theorem coord_mem_P (i : Fin 3) : coord i ∈ P 1 := by
  fin_cases i
  · simpa [mono] using (mono_mem_P (show 1+0+0 ≤ 1 by decide))
  · simpa [mono] using (mono_mem_P (show 0+1+0 ≤ 1 by decide))
  · simpa [mono] using (mono_mem_P (show 0+0+1 ≤ 1 by decide))

theorem mul_mem_P {n m : ℕ} {f g : C(Ω,ℝ)} (hf : f ∈ P n) (hg : g ∈ P m) :
    f*g ∈ P (n+m) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨a,b,c,ha,rfl⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨i,j,k,hi,rfl⟩
      have eq : mono a b c * mono i j k = mono (a+i) (b+j) (c+k) := by
        simp only [mono, pow_add]
        ring
      rw [eq]
      exact mono_mem_P (by omega)
    | zero => simp
    | add _ _ _ _ h h' => rw [mul_add]; exact (P _).add_mem h h'
    | smul r _ _ h => rw [mul_smul_comm]; exact (P _).smul_mem r h
  | zero => simp
  | add _ _ _ _ h h' => rw [add_mul]; exact (P _).add_mem h h'
  | smul r _ _ h => rw [smul_mul_assoc]; exact (P _).smul_mem r h

theorem pow_mem_P {f : C(Ω,ℝ)} (hf : f ∈ P 1) (n : ℕ) : f ^ n ∈ P n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_P _
  | succ n ih => rw [pow_succ]; exact mul_mem_P ih hf

def pull (q : E ≃ₗᵢ[ℝ] E) : C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ) where
  toFun f := ⟨fun x ↦ f (act q x),
    f.continuous.comp ((q.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply (q : E ≃ₗᵢ[ℝ] E) (f : C(Ω,ℝ)) (x : Ω) : pull q f x = f (act q x) :=
  rfl

theorem pull_coord_mem_P (q : E ≃ₗᵢ[ℝ] E) (i : Fin 3) : pull q (coord i) ∈ P 1 := by
  let v : E := EuclideanSpace.single i 1
  have eq : pull q (coord i) = ∑ j : Fin 3, q.symm v j • coord j := by
    ext x
    change q (x:E) i = _
    calc
      _ = inner ℝ v (q (x:E)) := by simp [v, EuclideanSpace.inner_single_left]
      _ = inner ℝ (q.symm v) (x:E) := by rw [q.symm.inner_map_eq_flip, q.symm_symm]
      _ = _ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ContinuousMap.sum_apply,
          mul_comm]
  rw [eq]
  exact (P 1).sum_mem (fun j _ ↦ (P 1).smul_mem _ (coord_mem_P j))

theorem pull_mem_P (q : E ≃ₗᵢ[ℝ] E) {n : ℕ} {f : C(Ω,ℝ)} (hf : f ∈ P n) :
    pull q f ∈ P n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨a,b,c,ha,rfl⟩
    have eq : pull q (mono a b c) =
        pull q (coord 0)^a * pull q (coord 1)^b * pull q (coord 2)^c := by
      ext x
      simp
    rw [eq]
    exact P_mono ha (mul_mem_P (mul_mem_P (pow_mem_P (pull_coord_mem_P q 0) _)
      (pow_mem_P (pull_coord_mem_P q 1) _)) (pow_mem_P (pull_coord_mem_P q 2) _))
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add]; exact (P _).add_mem h h'
  | smul r _ _ h => rw [map_smul]; exact (P _).smul_mem r h

def polyAlg : Subalgebra ℝ C(Ω,ℝ) where
  carrier := {f | ∃ n, f ∈ P n}
  zero_mem' := ⟨0, (P 0).zero_mem⟩
  one_mem' := ⟨0, one_mem_P 0⟩
  add_mem' := by
    rintro f g ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m, (P _).add_mem (P_mono (Nat.le_add_right n m) hn) (P_mono (Nat.le_add_left m n) hm)⟩
  mul_mem' := by
    rintro f g ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m, mul_mem_P hn hm⟩
  algebraMap_mem' r := ⟨0, by rw [Algebra.algebraMap_eq_smul_one]; exact (P 0).smul_mem r (one_mem_P 0)⟩

theorem separates : polyAlg.SeparatesPoints := by
  intro x y hxy
  have h : ∃ i : Fin 3, x.val i ≠ y.val i := by
    by_contra! h
    exact hxy (Subtype.ext (PiLp.ext h))
  obtain ⟨i,hi⟩ := h
  exact ⟨coord i, ⟨coord i, ⟨1, coord_mem_P i⟩, rfl⟩, hi⟩

theorem dense_P (f : C(Ω,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ g ∈ P n, ‖g - f‖ < ε := by
  obtain ⟨⟨g,hg⟩,hn⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    polyAlg separates f ε hε
  obtain ⟨n,h⟩ := hg
  exact ⟨n,g,h,hn⟩

end BorelEquidecomposition.Angular.Harmonic
