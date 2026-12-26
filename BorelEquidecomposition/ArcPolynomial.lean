module

public import BorelEquidecomposition.Action
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-! Along each great circle on the quaternion sphere a matrix coefficient
is a polynomial in the real part plus a signed square root times a second
polynomial. For diagonal coefficients the square-root part cancels. -/
@[expose] public section
noncomputable section
open Polynomial Set
namespace BorelEquidecomposition.Angular.Harmonic

def Arc (u : K) (n : ℕ) (f : K → ℝ) : Prop :=
  ∃ p q : ℝ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    ∀ g : K, ∀ t s : ℝ, g.val = t • (1:Quaternion ℝ) + s • u.val →
      f g = p.eval t + s * q.eval t

namespace Arc
variable {u : K} {n m : ℕ} {f h : K → ℝ}

theorem mono (a : Arc u n f) (e : n ≤ m) : Arc u m f := by
  obtain ⟨p,q,hp,hq,r⟩ := a
  exact ⟨p,q,hp.trans e,hq.trans e,r⟩

theorem const (u : K) (n : ℕ) (c : ℝ) : Arc u n (fun _ => c) :=
  ⟨C c,0,by simp,by simp,by simp⟩

theorem add (a : Arc u n f) (b : Arc u n h) : Arc u n (fun x => f x + h x) := by
  obtain ⟨p,q,hp,hq,r⟩ := a
  obtain ⟨P,Q,hP,hQ,R⟩ := b
  refine ⟨p+P,q+Q,natDegree_add_le_of_degree_le hp hP,
    natDegree_add_le_of_degree_le hq hQ,?_⟩
  intro g t s hg
  dsimp only
  rw [r g t s hg,R g t s hg,eval_add,eval_add]
  ring

theorem scale (a : Arc u n f) (c : ℝ) : Arc u n (fun x => c * f x) := by
  obtain ⟨p,q,hp,hq,r⟩ := a
  refine ⟨C c * p,C c * q,(natDegree_C_mul_le _ _).trans hp,(natDegree_C_mul_le _ _).trans hq,?_⟩
  intro g t s hg
  dsimp only
  rw [r g t s hg,eval_mul,eval_mul,eval_C]
  ring

theorem mul (hu : u.val.re = 0) (a : Arc u n f) (b : Arc u m h) :
    Arc u (n+m+2) (fun x => f x * h x) := by
  obtain ⟨p,q,hp,hq,r⟩ := a
  obtain ⟨P,Q,hP,hQ,R⟩ := b
  have k (a b : ℝ[X]) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ m) :
      (a*b).natDegree ≤ n+m := natDegree_mul_le.trans (Nat.add_le_add ha hb)
  refine ⟨p*P + (q*Q)*(1-X^2),p*Q + q*P,?_,?_,?_⟩
  · apply natDegree_add_le_of_degree_le (le_trans (k _ _ hp hP) (by omega))
    apply natDegree_mul_le.trans
    refine Nat.add_le_add (k _ _ hq hQ) ?_
    exact (natDegree_sub_le _ _).trans (by simp)
  · exact (natDegree_add_le_of_degree_le (k _ _ hp hQ) (k _ _ hq hP)).trans (by omega)
  intro g t s hg
  dsimp only
  have eq : t^2+s^2 = 1 := by rw [← norm_spin_plane u hu, ← hg,norm_K,one_pow]
  rw [r g t s hg,R g t s hg]
  simp only [eval_add,eval_mul,eval_sub,eval_one,eval_pow,eval_X]
  linear_combination (q.eval t * Q.eval t) * eq

theorem pow (hu : u.val.re = 0) (a : Arc u 2 f) (n : ℕ) :
    Arc u (4*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const u 0 1
  | succ n ih =>
    simp only [pow_succ]
    exact (ih.mul hu a).mono (by omega)

theorem coord (hu : u.val.re = 0) (x : Ω) (i : Fin 3) :
    Arc u 2 (fun g => (spin g • x : Ω).val i) := by
  obtain ⟨a,b,c,h⟩ := spin_plane u hu x i
  refine ⟨C a * X^2 + C c * (1-X^2), C b * X,?_,?_,?_⟩
  · refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp)))
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  intro g t s hg
  dsimp only
  have eq : t^2+s^2 = 1 := by rw [← norm_spin_plane u hu, ← hg,norm_K,one_pow]
  rw [h g t s hg]
  simp only [eval_add,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C]
  linear_combination c * eq

theorem eval_move (hu : u.val.re = 0) {p : C(Ω,ℝ)} (hp : p ∈ P n) (x : Ω) :
    Arc u (4*n+4) (fun g => move g p x) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,b,c,h,rfl⟩ := hp
    simp only [move_apply,mono_apply]
    exact ((((coord hu x 0).pow hu a).mul hu ((coord hu x 1).pow hu b)).mul hu
      ((coord hu x 2).pow hu c)).mono (by omega)
  | zero => simpa using const u (4*n+4) 0
  | add _ _ _ _ i j => simpa using i.add j
  | smul c _ _ i => simpa using i.scale c

theorem dual_move (hu : u.val.re = 0) {p : C(Ω,ℝ)} (hp : p ∈ P n)
    (w : C(Ω,ℝ)) : Arc u (4*n+4) (fun g => pair (move g p) w) := by
  let ev (x : Ω) : Module.Dual ℝ (P n) :=
    ⟨⟨fun f => f.val x,by intros; rfl⟩,by intros; rfl⟩
  let D := Submodule.span ℝ (range ev)
  have hbot : D.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply Subtype.ext
    ext x
    exact (Submodule.mem_dualCoannihilator _).mp hf (ev x) (Submodule.subset_span (mem_range_self x))
  have htop : D = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D),hbot,Submodule.dualAnnihilator_bot]
  let m (g : K) : P n := ⟨move g p,pull_mem_P _ hp⟩
  have test (L : Module.Dual ℝ (P n)) (hL : L ∈ D) :
      Arc u (4*n+4) (fun g => L (m g)) := by
    induction hL using Submodule.span_induction with
    | mem L hL =>
      obtain ⟨x,rfl⟩ := hL
      exact eval_move hu hp x
    | zero => exact const _ _ _
    | add _ _ _ _ i j => exact i.add j
    | smul c _ _ i => exact i.scale c
  have e : (fun g => pair (move g p) w) = fun g => pair w (move g p) := funext fun _ => pair_comm _ _
  rw [e]
  exact test ((pair w).domRestrict (P n)) (by rw [htop]; trivial)

end Arc
end BorelEquidecomposition.Angular.Harmonic
