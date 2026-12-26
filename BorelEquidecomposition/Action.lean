module

public import BorelEquidecomposition.Spin
public import BorelEquidecomposition.HarmonicLayer

@[expose] public section
noncomputable section
open MeasureTheory Module
namespace BorelEquidecomposition.Angular.Harmonic

def move (g : K) : C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ) :=
  pull (spin g).val.val.linearIsometryEquiv

theorem move_apply (g : K) (f : C(Ω,ℝ)) (x : Ω) :
    move g f x = f (spin g • x) := rfl

theorem move_mul (g h : K) (v : C(Ω,ℝ)) : move (g*h) v = move h (move g v) := by
  ext x
  simp only [move_apply,map_mul,mul_smul]

@[simp] theorem move_one (v : C(Ω,ℝ)) : move 1 v = v := by
  ext x
  simp [move_apply]

theorem move_pair (g : K) (f h : C(Ω,ℝ)) : pair (move g f) (move g h) = pair f h :=
  pair_pull _ _ _

theorem move_adj (g : K) (f h : C(Ω,ℝ)) : pair (move g f) h = pair f (move g⁻¹ h) := by
  have e := move_pair g f (move g⁻¹ h)
  rwa [← move_mul,inv_mul_cancel,move_one] at e

theorem move_mem (g : K) {n : ℕ} {f : C(Ω,ℝ)} (h : f ∈ H n) : move g f ∈ H n :=
  pull_mem_H _ h

structure Frame (n d : ℕ) where
  v : Fin d → C(Ω,ℝ)
  mem : ∀ i, v i ∈ H n
  ortho : ∀ i j, pair (v i) (v j) = if i=j then 1 else 0
  total : ∀ f ∈ H n, f = ∑ i, (pair f (v i)) • v i

namespace Frame
variable {n d : ℕ} (b : Frame n d)

theorem parseval {f : C(Ω,ℝ)} (hf : f ∈ H n) (h : C(Ω,ℝ)) :
    pair f h = ∑ i, pair f (b.v i) * pair (b.v i) h := by
  conv_lhs => rw [b.total f hf]
  simp [map_sum,LinearMap.sum_apply]

theorem square {f : C(Ω,ℝ)} (hf : f ∈ H n) :
    pair f f = ∑ i, pair f (b.v i)^2 := by
  exact (b.parseval hf _).trans (Finset.sum_congr rfl fun i _ => by rw [pair_comm _ f,sq])

end Frame

end BorelEquidecomposition.Angular.Harmonic
