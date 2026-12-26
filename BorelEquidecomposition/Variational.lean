module

public import BorelEquidecomposition.Partial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Variational selection of partial matchings

Choose near-optimal successors with errors tending to zero. The chain
limit has no strictly improving successor. For an augmenting path,
exponential expansion lets us charge all edited edges to the decrease in
the square-root potential.
-/

@[expose] public section

namespace BorelEquidecomposition.PM

/-- A chain limit attaining the infimum along the chain is minimal among
its successors, provided we chose increasingly accurate successors. -/
theorem minimum {α : Type*} [Nonempty α] (r : α → α → Prop) (f : α → ℝ)
    (nn : ∀ a, 0 ≤ f a) (refl : ∀ a, r a a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (limit : ∀ x : ℕ → α, (∀ i, r (x i) (x (i+1))) →
      ∃ y, (∀ i, r (x i) y) ∧ f y = ⨅ i, f (x i)) :
    ∃ a, ∀ b, r a b → f a ≤ f b := by
  classical
  have step (n : ℕ) (a : α) : ∃ b, r a b ∧
      ∀ c, r a c → f b < f c + 1 / ((n : ℝ) + 1) := by
    let T := f '' {b | r a b}
    have hne : T.Nonempty := ⟨f a, a, refl a, rfl⟩
    have hbd : BddBelow T := ⟨0, by rintro _ ⟨b, _, rfl⟩; exact nn b⟩
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨b, hb, rfl⟩, hl⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf T) hε)
    exact ⟨b, hb, fun c hc ↦ hl.trans_le
      (add_le_add_left (csInf_le hbd (show f c ∈ T from ⟨c, hc, rfl⟩)) _)⟩
  choose nextStep hstep hnear using step
  let x : ℕ → α := Nat.rec (motive := fun _ ↦ α) (Classical.arbitrary α) nextStep
  have he (n : ℕ) : x (n+1) = nextStep n (x n) := rfl
  obtain ⟨y, hy, hm⟩ := limit x (fun n ↦ he n ▸ hstep n (x n))
  have hbd : BddBelow (Set.range (fun i ↦ f (x i))) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact nn _⟩
  refine ⟨y, fun b hb ↦ ?_⟩
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  have h₁ : f y ≤ f (x (n+1)) := hm.trans_le (ciInf_le hbd (n+1))
  have h₂ := hnear n (x n) b (trans _ _ _ (hy n) hb)
  rw [he] at h₁
  linarith

/-- The deliberately loose constant handles the initial path lengths.
From three onwards the square grows by a factor less than two. -/
private lemma square_growth (n : ℕ) (hn : 0 < n) : (n : ℝ)^2 ≤ 625 * (2:ℝ)^(n-1) := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ n ih =>
    by_cases h : 3 ≤ n
    · have hr : (3 : ℝ) ≤ n := by exact_mod_cast h
      have hs : ((n : ℝ) + 1)^2 ≤ 2 * (n : ℝ)^2 := by
        linarith [sq_nonneg ((n : ℝ) - 3)]
      have hp : (2 : ℝ)^n = 2^(n-1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      rw [Nat.succ_sub_one, Nat.cast_succ, hp]
      linarith [ih (by omega)]
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl|rfl|rfl <;> norm_num

/-- An edit of size at most 2n times the gain fits inside the potential
drop. Factoring the difference of squares avoids dividing by the gain or
by a square root, so this also covers zero loss and ties. -/
theorem sqrt_edit {L t u : ℝ} {n : ℕ} (hn : 0 < n) (h : (2:ℝ)^(n-1) * t ≤ L)
    (hu : 0 ≤ u) (ht : u ≤ t) :
    (2*(n:ℝ))*(t-u) ≤ (100 * Real.sqrt L) * Real.sqrt t - (100 * Real.sqrt L) * Real.sqrt u := by
  have ht' := hu.trans ht
  have hL := le_trans (show 0 ≤ (2:ℝ)^(n-1) * t by positivity) h
  have h₁ : (n : ℝ) * Real.sqrt t ≤ 25 * Real.sqrt L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ht', Real.sq_sqrt hL]
    linarith [mul_le_mul_of_nonneg_right (square_growth n hn) ht']
  have h₂ := Real.sqrt_le_sqrt ht
  have h₃ : 2 * (n : ℝ) * (Real.sqrt t + Real.sqrt u) ≤ 100 * Real.sqrt L := by
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n : ℝ) by positivity)]
  calc
    _ = (2 * (n : ℝ) * (Real.sqrt t + Real.sqrt u)) * (Real.sqrt t - Real.sqrt u) := by
      rw [mul_assoc (2 * (n : ℝ)), ← sq_sub_sq, Real.sq_sqrt ht', Real.sq_sqrt hu]
    _ ≤ 100 * Real.sqrt L * (Real.sqrt t - Real.sqrt u) :=
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h₂)
    _ = _ := mul_sub _ _ _

end BorelEquidecomposition.PM
