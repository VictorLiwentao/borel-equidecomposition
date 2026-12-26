module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Compression by a bounded measurable field with positive local divergence

The integer step of Section 3. At the receiving end we reserve a slot for
each incoming unit of flow, even when the corresponding source is not in
the domain. This permits the assignment to depend only on the finitely
many incoming weights and avoids any freeness assumption on the action.
-/

@[expose] public section
noncomputable section

open scoped Pointwise
open Finset

namespace BorelEquidecomposition.Compression

section Slots

variable {I : Type*} [Fintype I]

/-- An enumeration of the slots of a finite array of natural numbers. -/
def slots (w : I → ℕ) : (Σ i, Fin (w i)) ≃ Fin (∑ i, w i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

def encode (w : I → ℕ) (p : I × ℕ) : ℕ :=
  if h : p.2 < w p.1 then (slots w ⟨p.1, p.2, h⟩).val else 0

def decode [Inhabited I] (w : I → ℕ) (n : ℕ) : I × ℕ :=
  if h : n < ∑ i, w i then
    let q := (slots w).symm ⟨n, h⟩
    (q.1, q.2.val)
  else (default, 0)

theorem encode_spec [Inhabited I] (w : I → ℕ) (p : I × ℕ) (h : p.2 < w p.1) :
    encode w p < ∑ i, w i ∧ decode w (encode w p) = p := by
  unfold encode
  rw [dite_eq_left h]
  refine ⟨Fin.isLt _, ?_⟩
  unfold decode
  rw [dite_eq_left (Fin.isLt _)]
  exact congrArg (fun q : Σ i, Fin (w i) => (q.1,q.2.val))
    ((slots w).symm_apply_apply ⟨p.1,p.2,h⟩)

private theorem decode_spec [Inhabited I] (w : I → ℕ) (n : ℕ) (h : n < ∑ i, w i) :
    (decode w n).2 < w (decode w n).1 ∧ encode w (decode w n) = n := by
  unfold decode
  rw [dite_eq_left h]
  let q := (slots w).symm ⟨n,h⟩
  change q.2.val < w q.1 ∧ encode w (q.1, q.2.val) = n
  refine ⟨q.2.isLt, ?_⟩
  have hq : (slots w q).val = n := by simp [q]
  simpa [encode, q.2.isLt] using hq

end Slots

variable {G X : Type*} [Group G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X]

section Routing

variable {I : Type*} [Fintype I] [Inhabited I]

/-- The capacity of each separately labelled incoming edge at the destination. -/
private def incoming (a : I → G) (w : X → I → ℕ) (y : X) (i : I) :=
  w ((a i)⁻¹ • y) i

private def route (a : I → G) (w : X → I → ℕ) (p : X × ℕ) : X × ℕ :=
  let r := decode (w p.1) p.2
  let y := a r.1 • p.1
  (y, encode (incoming a w y) r)

private def reverseRoute (a : I → G) (w : X → I → ℕ) (p : X × ℕ) : X × ℕ :=
  let r := decode (incoming a w p.1) p.2
  let x := (a r.1)⁻¹ • p.1
  (x, encode (w x) r)

omit [MeasurableSpace X] [MeasurableConstSMul G X] in
private theorem route_spec (a : I → G) (w : X → I → ℕ) (p : X × ℕ)
    (hp : p.2 < ∑ i, w p.1 i) :
    (route a w p).2 < ∑ i, incoming a w (route a w p).1 i ∧
    reverseRoute a w (route a w p) = p := by
  let r := decode (w p.1) p.2
  let y := a r.1 • p.1
  have hy : (a r.1)⁻¹ • y = p.1 := inv_smul_smul _ _
  obtain ⟨hr,he⟩ := decode_spec (w p.1) p.2 hp
  have hi : r.2 < incoming a w y r.1 := by unfold incoming; rw [hy]; exact hr
  obtain ⟨hb, hd⟩ := encode_spec _ _ hi
  refine ⟨hb, ?_⟩
  change reverseRoute a w (y, encode (incoming a w y) r) = p
  simp only [reverseRoute, hd, hy]
  exact Prod.ext rfl he

private theorem measurable_route (a : I → G) (w : X → I → ℕ) (hw : Measurable w) :
    Measurable (route a w) := by
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have hinc : Measurable (incoming a w) := by
    apply Measurable.of_eval
    exact fun i => (measurable_pi_apply i).comp (hw.comp (measurable_const_smul (a i)⁻¹))
  have hd : Measurable (fun p : X × ℕ => decode (w p.1) p.2) :=
    (measurable_of_countable (fun r : (I → ℕ) × ℕ => decode r.1 r.2)).comp
      ((hw.comp measurable_fst).prodMk measurable_snd)
  have act : Measurable (fun p : X × I => a p.2 • p.1) :=
    measurable_from_prod_countable_left (fun i => measurable_const_smul (a i))
  have hy := act.comp (measurable_fst.prodMk (measurable_fst.comp hd))
  exact hy.prodMk ((measurable_of_countable
    (fun r : (I → ℕ) × (I × ℕ) => encode r.1 r.2)).comp ((hinc.comp hy).prodMk hd))

end Routing

variable [DecidableEq G]

/-- Compression using words of length at most n. Labels are zero-based.
No properties of the total extension outside the specified source are required. -/
def Moves (S : Finset G) (n : ℕ) (D : Set X) (a b : ℕ) : Prop :=
  ∃ f : X × ℕ → X × ℕ, Measurable f ∧ Set.InjOn f (D ×ˢ Set.Iio a) ∧
    ∀ p ∈ (D ×ˢ Set.Iio a), (f p).2 < b ∧
      ∃ g ∈ ((insert 1 S)^n), (f p).1 = g • p.1

/-- All points that can be reached by at most n generators of S. -/
def reach (S : Finset G) (n : ℕ) (D : Set X) : Set X :=
  ((↑((insert 1 S) ^ n) : Set G) • D)

variable {S : Finset G} {D : Set X} {a b c n m : ℕ}

omit [MeasurableConstSMul G X] in
theorem Moves.refl : Moves S 0 D a a := by
  refine ⟨id, measurable_id, Function.injective_id.injOn, ?_⟩
  intro p hp
  exact ⟨hp.2, 1, by simp, by simp⟩

omit [MeasurableConstSMul G X] in
theorem Moves.trans (u : Moves S n D a b) (v : Moves S m (reach S n D) b c) :
    Moves S (n+m) D a c := by
  obtain ⟨f,hf,hfi,hfm⟩ := u
  obtain ⟨g,hg,hgi,hgm⟩ := v
  have hmaps : Set.MapsTo f (D ×ˢ Set.Iio a) (reach S n D ×ˢ Set.Iio b) := by
    intro p hp
    obtain ⟨hb,w,hw,he⟩ := hfm p hp
    exact ⟨Set.mem_smul.mpr ⟨w,hw,p.1,hp.1,he.symm⟩,hb⟩
  refine ⟨g ∘ f, hg.comp hf, hgi.comp hfi hmaps, ?_⟩
  intro p hp
  obtain ⟨_,u,hu,eu⟩ := hfm p hp
  obtain ⟨hc,v,hv,ev⟩ := hgm (f p) (hmaps hp)
  refine ⟨hc,v*u,?_,?_⟩
  · rw [Nat.add_comm, pow_add]
    exact Finset.mem_mul.mpr ⟨v,hv,u,hu,rfl⟩
  · simp only [Function.comp_apply, ev, eu, mul_smul]

omit [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem reach_add (S : Finset G) (m n : ℕ) (D : Set X) :
    reach S (n+m) D = reach S m (reach S n D) := by
  unfold reach
  rw [Nat.add_comm, pow_add, Finset.coe_mul, mul_smul]

section OneStep

/-- Route t parallel copies at once. The stationary edge is labelled none
and receives the slack between the number of labels and the outgoing flow. -/
private def weights (S : Finset G) (f : G → X → ℕ) (b t : ℕ) (x : X) :
    Option S → ℕ
  | none => (b+1 - ∑ g ∈ S, f g x)*t
  | some g => f g x*t

private def direction (S : Finset G) : Option S → G
  | none => 1
  | some g => g.val

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] [DecidableEq G] in
private theorem measurable_weights (f : G → X → ℕ)
    (hf : ∀ g ∈ S, Measurable (f g)) (b t : ℕ) :
    Measurable (weights S f b t) := by
  apply Measurable.of_eval
  rintro (_|g)
  · have ho := S.measurable_sum hf
    exact (measurable_of_countable (fun o : ℕ => (b+1-o)*t)).comp ho
  · exact (measurable_of_countable (fun o : ℕ => o*t)).comp (hf g g.2)

theorem oneStep (f : G → X → ℕ) (hf : ∀ g ∈ S, Measurable (f g))
    (bound : ∀ x, ∑ g ∈ S, f g x ≤ b)
    (div : ∀ y ∈ reach S 1 D, (∑ g ∈ S, f g (g⁻¹ • y)) + 1 ≤ ∑ g ∈ S, f g y)
    (t : ℕ) :
    Moves S 1 D ((b+1)*t) (b*t) := by
  let w := weights S f b t
  let a := direction S
  let F := route a w
  have src (x : X) : ∑ i, w x i = (b+1)*t := by
    rw [Fintype.sum_option]
    change (b+1 - ∑ g ∈ S, f g x)*t + (∑ g : S, f g.val x*t) = _
    rw [← Finset.sum_mul, Finset.sum_coe_sort S (fun g => f g x), ← Nat.add_mul,
      Nat.sub_add_cancel ((bound x).trans (Nat.le_succ _))]
  have dst (y : X) (hy : y ∈ reach S 1 D) :
      ∑ i, incoming a w y i ≤ b*t := by
    rw [Fintype.sum_option]
    change (b+1 - ∑ g ∈ S, f g ((1:G)⁻¹ • y))*t +
      (∑ g : S, f g.val (g.val⁻¹ • y)*t) ≤ _
    rw [inv_one, one_smul, ← Finset.sum_mul, Finset.sum_coe_sort S (fun g => f g (g⁻¹ • y)),
      ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by have := div y hy; have := bound y; omega)
  have spec (p : X × ℕ) (hp : p ∈ D ×ˢ Set.Iio ((b+1)*t)) :
      (F p).2 < ∑ i, incoming a w (F p).1 i ∧ reverseRoute a w (F p) = p :=
    route_spec a w p (by rw [src]; exact hp.2)
  refine ⟨F, measurable_route a w (measurable_weights f hf b t), ?_, ?_⟩
  · intro p hp q hq he
    exact (spec p hp).2.symm.trans ((congrArg (reverseRoute a w) he).trans (spec q hq).2)
  · intro p hp
    have ha (i : Option S) : a i ∈ (insert 1 S)^1 := by
      rw [pow_one]
      cases i with
      | none => exact mem_insert_self ..
      | some g => exact mem_insert_of_mem g.2
    let g := a (decode (w p.1) p.2).1
    have hy : (F p).1 ∈ reach S 1 D := Set.mem_smul.mpr ⟨g,ha _,p.1,hp.1,rfl⟩
    exact ⟨(spec p hp).1.trans_le (dst _ hy),g,ha _,rfl⟩

end OneStep

omit [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem reach_mono (S : Finset G) (D : Set X) {n m : ℕ} (h : n ≤ m) :
    reach S n D ⊆ reach S m D := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [reach_add]
  clear h
  have h1 : (1 : G) ∈ (insert 1 S) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact Finset.mem_mul.mpr ⟨1,ih,1,mem_insert_self ..,one_mul _⟩
  exact fun x hx => Set.mem_smul.mpr ⟨1,h1,x,hx,one_smul G x⟩

/-- Any number of one-step reductions, with t copies routed in parallel. -/
theorem contract (f : G → X → ℕ) (hf : ∀ g ∈ S, Measurable (f g))
    (bound : ∀ x, ∑ g ∈ S, f g x ≤ b) (r t : ℕ)
    (div : ∀ y ∈ reach S r D, (∑ g ∈ S, f g (g⁻¹ • y)) + 1 ≤ ∑ g ∈ S, f g y) :
    Moves S r D ((b+r)*t) (b*t) := by
  induction r generalizing D with
  | zero => exact Moves.refl
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.add_comm r 1]
    refine Moves.trans (oneStep (D := D) (b := b+r) f hf
      (fun x => (bound x).trans (Nat.le_add_right _ _))
      (fun y hy => div y (reach_mono S D (Nat.succ_pos r) hy)) t) ?_
    apply ih
    rw [← reach_add, Nat.add_comm]
    exact div

/-- The number of steps to halve the number of copies is b, independently
of the number of parallel blocks. -/
theorem integerCompress (f : G → X → ℕ) (hf : ∀ g ∈ S, Measurable (f g))
    (bound : ∀ x, ∑ g ∈ S, f g x ≤ b) (k : ℕ)
    (div : ∀ y ∈ reach S (k*b) D, (∑ g ∈ S, f g (g⁻¹ • y)) + 1 ≤ ∑ g ∈ S, f g y) :
    Moves S (k*b) D (2^k*b) b := by
  induction k generalizing D with
  | zero =>
    rw [zero_mul, pow_zero, one_mul]
    exact Moves.refl
  | succ k ih =>
    have hstep := contract (D := D) f hf bound b (2^k)
      (fun y hy => div y (reach_mono S D (Nat.le_mul_of_pos_left b (Nat.succ_pos k)) hy))
    have htotal : (k+1)*b = b + k*b := by ring
    have hsrc : 2^(k+1)*b = (b+b)*2^k := by ring
    rw [htotal, hsrc]
    rw [Nat.mul_comm b (2^k)] at hstep
    refine hstep.trans (ih ?_)
    rw [← reach_add, ← htotal]
    exact div

/-- Integer capacity from the size of the generating set and the gap. -/
def capacity (S : Finset G) (η : ℝ) : ℕ :=
  S.card * ⌈8 * (S.card + 1 : ℝ) / η⌉₊

private def rounded (S : Finset G) (H : G → X → ℝ) (g : G) (x : X) :=
  ⌊((S.card : ℝ) + 1) * H g x⌋₊

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] [DecidableEq G]
  [MeasurableSpace X] in
private theorem rounded_bound {η : ℝ} (H : G → X → ℝ)
    (bound : ∀ g ∈ S, ∀ x, H g x ≤ 8 / η) (x : X) :
    ∑ g ∈ S, rounded S H g x ≤ capacity S η := by
  have hx (g : G) (hg : g ∈ S) : rounded S H g x ≤ ⌈8 * (S.card + 1 : ℝ) / η⌉₊ := by
    apply Nat.floor_le_of_le
    refine le_trans ?_ (Nat.le_ceil _)
    calc
      _ ≤ ((S.card : ℝ)+1) * (8 / η) :=
        mul_le_mul_of_nonneg_left (bound g hg x) (by positivity)
      _ = _ := by rw [← mul_div_assoc, mul_comm]
  exact (Finset.sum_le_sum hx).trans (by simp [capacity])

omit [MeasurableSpace X] [MeasurableConstSMul G X] [DecidableEq G] in
private theorem rounded_div (H : G → X → ℝ) (nonneg : ∀ g ∈ S, ∀ x, 0 ≤ H g x)
    (y : X) (div : 1 ≤ ∑ g ∈ S, (H g y - H g (g⁻¹ • y))) :
    (∑ g ∈ S, rounded S H g (g⁻¹ • y)) + 1 ≤ ∑ g ∈ S, rounded S H g y := by
  let s : ℝ := (S.card : ℝ) + 1
  have hs : 0 ≤ s := by unfold s; positivity
  have h (g : G) (hg : g ∈ S) :
      s * (H g y - H g (g⁻¹ • y)) ≤
        (rounded S H g y : ℝ) + 1 - (rounded S H g (g⁻¹ • y) : ℝ) := by
    rw [mul_sub]
    exact sub_le_sub (Nat.lt_floor_add_one _).le
      (Nat.floor_le (mul_nonneg hs (nonneg g hg _)))
  have ht := (mul_le_mul_of_nonneg_left div hs)
  rw [mul_one, Finset.mul_sum] at ht
  have hc := ht.trans (Finset.sum_le_sum h)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum, ← Nat.cast_sum] at hc
  have hreal : ((∑ g ∈ S, rounded S H g (g⁻¹ • y) : ℕ) : ℝ) + 1 ≤
      ((∑ g ∈ S, rounded S H g y : ℕ) : ℝ) := by
    unfold s at hc
    linarith
  exact_mod_cast hreal

/-- Section 3, compression lemma, with the domain already restricted to the
invariant null set. The field need only have positive divergence throughout
the indicated neighbourhood. The map is measurable and injective on the
entire source, and each point moves by at most k times the capacity. -/
theorem compress {η : ℝ} (H : G → X → ℝ) (hH : ∀ g ∈ S, Measurable (H g))
    (nonneg : ∀ g ∈ S, ∀ x, 0 ≤ H g x) (bound : ∀ g ∈ S, ∀ x, H g x ≤ 8 / η)
    (k : ℕ) (div : ∀ y ∈ reach S (k * capacity S η) D,
      1 ≤ ∑ g ∈ S, (H g y - H g (g⁻¹ • y))) :
    Moves S (k * capacity S η) D (2^k * capacity S η) (capacity S η) :=
  integerCompress (rounded S H)
    (fun g hg => (measurable_const.mul (hH g hg)).nat_floor)
    (rounded_bound H bound) k (fun y hy => rounded_div H nonneg y (div y hy))

omit [MulAction G X] [MeasurableConstSMul G X] in
theorem selectMove (F : Finset G) (test : G → Set X)
    (h : ∀ g, MeasurableSet (test g)) :
    ∃ w : X → G, (∀ V : Set G, MeasurableSet (w ⁻¹' V)) ∧
      ∀ x, (∃ g ∈ F, x ∈ test g) → w x ∈ F ∧ x ∈ test (w x) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun V => by
      by_cases h1 : (1:G) ∈ V <;> simp [Set.preimage, h1], by simp⟩
  | @insert g F _ ih =>
    obtain ⟨w,hw,ht⟩ := ih
    refine ⟨fun x => if x ∈ test g then g else w x, ?_, ?_⟩
    · intro V
      have he : (fun x => if x ∈ test g then g else w x) ⁻¹' V =
          (test g ∩ (fun _ : X => g) ⁻¹' V) ∪ ((test g)ᶜ ∩ w ⁻¹' V) := by
        ext x
        by_cases hx : x ∈ test g <;> simp [hx]
      rw [he]
      have hc : MeasurableSet ((fun _ : X => g) ⁻¹' V) := by
        by_cases hg : g ∈ V <;> simp [Set.preimage, hg]
      exact ((h g).inter hc).union ((h g).compl.inter (hw V))
    · rintro x ⟨v,hv,hx⟩
      dsimp only
      split_ifs with hm
      · exact ⟨mem_insert_self ..,hm⟩
      · have hv' : v ∈ F := (mem_insert.mp hv).resolve_left (fun he => hm (he ▸ hx))
        obtain ⟨ha,hb⟩ := ht x ⟨v,hv',hx⟩
        exact ⟨mem_insert_of_mem ha,hb⟩

omit [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem reach_inter {Y : Set X} (hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y)
    (n : ℕ) (D : Set X) : reach S n (D ∩ Y) ⊆ reach S n D ∩ Y := by
  have acts (g : G) (hg : g ∈ (insert 1 S)^n) (x : X) (hx : x ∈ Y) : g • x ∈ Y := by
    induction n generalizing g with
    | zero =>
      have h1 : g = 1 := by simpa using hg
      simpa [h1] using hx
    | succ n ih =>
      rw [pow_succ'] at hg
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
      rw [mul_smul]
      rcases mem_insert.mp ha with rfl | ha
      · simpa using ih b hb
      · exact hi a ha _ (ih b hb)
  intro y hy
  obtain ⟨g,hg,x,hx,rfl⟩ := Set.mem_smul.mp hy
  exact ⟨Set.mem_smul.mpr ⟨g,hg,x,hx.1,rfl⟩,acts g hg x hx.2⟩

/-- The compression conclusion with the original two sets, recording a
finite-valued measurable choice of the word at each point. -/
theorem compressInvariant [MeasurableEq X] {η : ℝ} {Y K : Set X}
    (hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y)
    (H : G → X → ℝ) (hH : ∀ g, Measurable (H g))
    (bound : ∀ g x, H g x ∈ Set.Icc 0 (2 * (4 / η)))
    (div : ∀ x ∈ K ∩ Y, 1 ≤ ∑ g ∈ S, (H g x - H g (g⁻¹ • x)))
    (k : ℕ) (hK : reach S (k * capacity S η) D ⊆ K) :
    ∃ (f : X × ℕ → X × ℕ) (w : X × ℕ → G),
      Measurable f ∧ (∀ V : Set G, MeasurableSet (w ⁻¹' V)) ∧
      Set.InjOn f ((D ∩ Y) ×ˢ Set.Iio (2^k * capacity S η)) ∧
      Set.MapsTo f ((D ∩ Y) ×ˢ Set.Iio (2^k * capacity S η))
        ((reach S (k * capacity S η) D ∩ Y) ×ˢ Set.Iio (capacity S η)) ∧
      ∀ p ∈ (D ∩ Y) ×ˢ Set.Iio (2^k * capacity S η),
        w p ∈ (insert 1 S) ^ (k * capacity S η) ∧ (f p).1 = w p • p.1 := by
  have hreach := reach_inter hi (k * capacity S η) D
  have hb (g : G) (_ : g ∈ S) (x : X) : H g x ≤ 8 / η := by
    exact (bound g x).2.trans (by rw [← mul_div_assoc]; norm_num)
  obtain ⟨f,hf,hfi,hfm⟩ := compress (D := D ∩ Y) H (fun g _ => hH g)
    (fun g _ x => (bound g x).1) hb k
    (fun x hx => div x ⟨hK (hreach hx).1,(hreach hx).2⟩)
  obtain ⟨w,hw,hwm⟩ := selectMove ((insert 1 S) ^ (k * capacity S η))
    (fun g => {p : X × ℕ | (f p).1 = g • p.1})
    (fun g => measurableSet_eq_fun hf.fst (measurable_fst.const_smul g))
  refine ⟨f,w,hf,hw,hfi,?_,fun p hp => hwm p (hfm p hp).2⟩
  intro p hp
  obtain ⟨hb,g,hg,he⟩ := hfm p hp
  exact ⟨hreach (Set.mem_smul.mpr ⟨g,hg,p.1,hp.1,he.symm⟩),hb⟩

end BorelEquidecomposition.Compression
