module

public import BorelEquidecomposition.Compression

/-!
# Finite labelled comparisons, folding and strict compression

Section 4. The comparison specifies the allowed finite list. In particular
the list in the folding theorem depends on the given generators, the cube
indices and the number of desired labels, independently of the choice of
invariant set. The covering used to fold back need not be disjoint.
-/

@[expose] public section
noncomputable section

open scoped Pointwise
open Finset

namespace BorelEquidecomposition

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Comparison of two labelled sets by a measurable injection whose
spatial component acts pointwise by elements of the finite list W. -/
def Copies (W : Finset G) (E H : Set X) (a b : ℕ) : Prop :=
  ∃ f : X × ℕ → X × ℕ, Measurable f ∧ Set.InjOn f (E ×ˢ Set.Iio a) ∧
    ∀ p ∈ E ×ˢ Set.Iio a,
      (f p).1 ∈ H ∧ (f p).2 < b ∧ ∃ w ∈ W, (f p).1 = w • p.1

variable {E H K : Set X} {W V S : Finset G} {n a b c : ℕ}

theorem Compression.Moves.copies [DecidableEq G] (u : Compression.Moves S n E a b) :
    Copies ((insert 1 S)^n) E (Compression.reach S n E) a b := by
  obtain ⟨f,hf,hi,hm⟩ := u
  refine ⟨f,hf,hi,?_⟩
  intro p hp
  obtain ⟨hb,w,hw,he⟩ := hm p hp
  exact ⟨Set.mem_smul.mpr ⟨w,hw,p.1,hp.1,he.symm⟩,hb,w,hw,he⟩

theorem Copies.trans [DecidableEq G] (u : Copies W E H a b) (v : Copies V H K b c) :
    Copies (V * W) E K a c := by
  obtain ⟨f,hf,hfi,hfm⟩ := u
  obtain ⟨g,hg,hgi,hgm⟩ := v
  have hmaps : Set.MapsTo f (E ×ˢ Set.Iio a) (H ×ˢ Set.Iio b) :=
    fun p hp => ⟨(hfm p hp).1,(hfm p hp).2.1⟩
  refine ⟨g ∘ f, hg.comp hf, hgi.comp hfi hmaps, ?_⟩
  intro p hp
  obtain ⟨_,_,u,hu,eu⟩ := hfm p hp
  obtain ⟨hk,hc,v,hv,ev⟩ := hgm (f p) (hmaps hp)
  exact ⟨hk,hc,v*u,mem_mul.mpr ⟨v,hv,u,hu,rfl⟩, by simp only [Function.comp_apply,ev,eu,mul_smul]⟩

theorem Copies.restrict (u : Copies W E H a b) (h : c ≤ a) :
    Copies W E H c b := by
  obtain ⟨f,hf,hfi,hfm⟩ := u
  have sub : E ×ˢ Set.Iio c ⊆ E ×ˢ Set.Iio a :=
    fun p hp => ⟨hp.1,lt_of_lt_of_le hp.2 h⟩
  exact ⟨f,hf,hfi.mono sub,fun p hp => hfm p (sub hp)⟩

/-- Extend a self-comparison by leaving r extra copies in their own range. -/
theorem Copies.pad [DecidableEq G] (u : Copies W E E a b) (r : ℕ) :
    Copies (insert 1 W) E E (a+r) (b+r) := by
  obtain ⟨f,hf,hfi,hfm⟩ := u
  let g (p : X × ℕ) := (p.1,b + (p.2 - a))
  let F (p : X × ℕ) := if p.2 < a then f p else g p
  have hg : Measurable g :=
    measurable_fst.prodMk ((measurable_of_countable (fun i : ℕ => b+(i-a))).comp measurable_snd)
  have hF : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const) hf hg
  refine ⟨F,hF,?_,?_⟩
  · intro p hp q hq he
    unfold F at he
    split_ifs at he with hpa hqa hqa
    · exact hfi ⟨hp.1,hpa⟩ ⟨hq.1,hqa⟩ he
    · have hb := (hfm p ⟨hp.1,hpa⟩).2.1
      rw [he] at hb
      exact (Nat.not_lt_of_ge (Nat.le_add_right _ _) hb).elim
    · have hb := (hfm q ⟨hq.1,hqa⟩).2.1
      rw [← he] at hb
      exact (Nat.not_lt_of_ge (Nat.le_add_right _ _) hb).elim
    · have hh := congrArg Prod.snd he
      change b+(p.2-a) = b+(q.2-a) at hh
      have hfst := congrArg Prod.fst he
      exact Prod.ext hfst (by omega)
  · intro p hp
    unfold F
    split_ifs with hpa
    · obtain ⟨hE,hb,w,hw,he⟩ := hfm p ⟨hp.1,hpa⟩
      exact ⟨hE,hb.trans_le (Nat.le_add_right ..),w,mem_insert_of_mem hw,he⟩
    · have hr : p.2 < a + r := hp.2
      exact ⟨hp.1,show b + (p.2 - a) < b + r by omega,1,mem_insert_self ..,(one_smul G _).symm⟩

/-- Strict compression suffices at one multiplicity. Arbitrary t then
uses at most t successive applications of the same fixed list. -/
theorem Copies.amplify [DecidableEq G] (u : Copies W E E a b) (h : b < a) (t : ℕ) :
    Copies ((insert 1 W)^t) E E t b := by
  have h₁ := u.restrict (Nat.succ_le_of_lt h)
  suffices hx : Copies ((insert 1 W)^t) E E (b+t) b from hx.restrict (Nat.le_add_left _ _)
  induction t with
  | zero =>
    exact ⟨id,measurable_id,Function.injective_id.injOn,fun p hp =>
      ⟨hp.1,hp.2,1,by simp,by simp⟩⟩
  | succ t ih =>
    rw [pow_succ, show b+(t+1) = b+1+t by omega]
    exact (h₁.pad t).trans ih

variable [MeasurableConstSMul G X]

open Compression (encode decode encode_spec selectMove)

/-- Fold a set covered by finitely many translates of H into H, recording
the selected motion in a disjoint block of labels. -/
theorem foldCopies (T : Finset G) (hT : T.Nonempty)
    (hH : MeasurableSet H) (cover : ∀ x ∈ E, ∃ g ∈ T, g • x ∈ H) (b : ℕ) :
    Copies T E H b (T.card*b) := by
  classical
  let : Inhabited T := ⟨⟨hT.choose,hT.choose_spec⟩⟩
  let : MeasurableSpace T := ⊤
  let : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  obtain ⟨w,hw,hwm⟩ := selectMove T (fun g => {x | g • x ∈ H})
      (fun g => measurable_const_smul g hH)
  let r : G → T := fun g => if h : g ∈ T then ⟨g,h⟩ else default
  let i : X → T := fun x => r (w x)
  have hi : Measurable i := fun V _ => hw (r ⁻¹' V)
  have hix (x : X) (hx : x ∈ E) : (i x).val • x ∈ H := by
    obtain ⟨hg, hm⟩ := hwm x (cover x hx)
    simpa [i,r,hg] using (show w x • x ∈ H from hm)
  let u := fun _ : T => b
  have hu : (∑ j, u j) = T.card*b := by simp [u]
  let f (p : X × ℕ) := ((i p.1).val • p.1, encode u (i p.1,p.2))
  have ha : Measurable (fun p : X × T => p.2.val • p.1) :=
    measurable_from_prod_countable_left (fun g => measurable_const_smul g.val)
  have hf : Measurable f :=
    (ha.comp (measurable_fst.prodMk (hi.comp measurable_fst))).prodMk
      ((measurable_of_countable (encode u)).comp ((hi.comp measurable_fst).prodMk measurable_snd))
  refine ⟨f,hf,?_,?_⟩
  · intro p hp q hq he
    have hb := congrArg Prod.snd he
    change encode u (i p.1,p.2) = encode u (i q.1,q.2) at hb
    have hh := (encode_spec u (i p.1,p.2) hp.2).2.symm.trans
      ((congrArg (decode u) hb).trans (encode_spec u (i q.1,q.2) hq.2).2)
    obtain ⟨hg,hn⟩ := Prod.mk.inj hh
    have ha' := congrArg Prod.fst he
    change (i p.1).val • p.1 = (i q.1).val • q.1 at ha'
    rw [hg] at ha'
    exact Prod.ext (MulAction.injective _ ha') hn
  · intro p hp
    have hb := (encode_spec u (i p.1,p.2) hp.2).1
    rw [hu] at hb
    exact ⟨hix _ hp.1,hb,(i p.1).val,(i p.1).property,rfl⟩

/-- Overlapping translates are permitted. Folding uses their inverses. -/
theorem foldCover [DecidableEq G] (T : Finset G) (hT : T.Nonempty)
    (hH : MeasurableSet H) (cover : E ⊆ (↑T : Set G) • H) (b : ℕ) :
    Copies T⁻¹ E H b (T.card*b) := by
  have hti : T⁻¹.Nonempty := by
    obtain ⟨t,ht⟩ := hT
    exact ⟨t⁻¹,by simpa using ht⟩
  rw [← Finset.card_inv T]
  apply foldCopies _ hti hH
  intro x hx
  obtain ⟨t,ht,y,hy,rfl⟩ := Set.mem_smul.mp (cover hx)
  exact ⟨t⁻¹,by simpa using ht,by simpa using hy⟩

/-- The finite comparison in Lemma 4.2. If the number of translates needed
to cover the enlarged set is smaller than the reduction ratio, we can
compress arbitrarily many labels to a single fixed number of labels. -/
theorem folding [DecidableEq G] (u : Compression.Moves S n E a b)
    (T : Finset G) (hT : T.Nonempty) (hE : MeasurableSet E)
    (cover : Compression.reach S n E ⊆ (↑T : Set G) • E)
    (h : T.card*b < a) (t : ℕ) :
    Copies ((insert 1 (T⁻¹ * (insert 1 S)^n))^t) E E t (T.card*b) :=
  (u.copies.trans (foldCover T hT hE cover b)).amplify h t

/-- Realize each label in its own translate. No measurable selection is
needed because ℕ is discrete and only the first b labels occur. -/
theorem packCopies (v : ℕ → G)
    (hv : ∀ j < b, v j ∈ V)
    (hH : ∀ j < b, ∀ x ∈ E, v j • x ∈ H)
    (hdis : ∀ i < b, ∀ j < b, ∀ x ∈ E, ∀ y ∈ E, v i • x = v j • y → i = j) :
    Copies V E H b 1 := by
  let f (p : X × ℕ) := (v p.2 • p.1, (0:ℕ))
  have hf : Measurable f :=
    measurable_from_prod_countable_left fun j =>
      (measurable_const_smul (v j)).prodMk measurable_const
  refine ⟨f,hf,?_,?_⟩
  · intro p hp q hq he
    have hx := congrArg Prod.fst he
    change v p.2 • p.1 = v q.2 • q.1 at hx
    have hij := hdis p.2 hp.2 q.2 hq.2 p.1 hp.1 q.1 hq.1 hx
    rw [hij] at hx
    exact Prod.ext (MulAction.injective _ hx) hij
  · intro p hp
    exact ⟨hH p.2 hp.2 p.1 hp.1,Nat.one_pos,v p.2,hv _ hp.2,rfl⟩

omit [MeasurableConstSMul G X] in
theorem Copies.enlargeTarget (u : Copies W E H a b) (h : H ⊆ K) :
    Copies W E K a b := by
  obtain ⟨f,hf,hfi,hfm⟩ := u
  exact ⟨f,hf,hfi,fun p hp => ⟨h (hfm p hp).1,(hfm p hp).2⟩⟩

/-- The finite list and multiplicity in folding, before choosing the
invariant set. The hypotheses concern only a cover of the enlarged
domain and a local field. -/
theorem foldCompress [DecidableEq G] {D Y : Set X} {η : ℝ}
    (hD : MeasurableSet D) (hY : MeasurableSet Y)
    (hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y)
    (h : G → X → ℝ) (hh : ∀ g, Measurable (h g))
    (bound : ∀ g x, h g x ∈ Set.Icc 0 (2 * (4 / η)))
    (div : ∀ x ∈ K ∩ Y, 1 ≤ ∑ g ∈ S, (h g x - h g (g⁻¹ • x)))
    (k : ℕ) (hK : Compression.reach S (k * Compression.capacity S η) D ⊆ K)
    (T : Finset G) (hT : T.Nonempty) (cover : K ⊆ (↑T : Set G) • D)
    (hinv : ∀ g ∈ T, ∀ x : X, g • x ∈ Y → x ∈ Y)
    (strict : T.card < 2^k) (hC : 0 < Compression.capacity S η) (t : ℕ) :
    Copies ((insert 1 (T⁻¹ * (insert 1 S)^(k * Compression.capacity S η)))^t)
      (D ∩ Y) (D ∩ Y) t (T.card * Compression.capacity S η) := by
  have hreach := Compression.reach_inter hi (k * Compression.capacity S η) D
  have hb (g : G) (_ : g ∈ S) (x : X) : h g x ≤ 8 / η :=
    (bound g x).2.trans (by rw [← mul_div_assoc]; norm_num)
  have u := Compression.compress (D := D ∩ Y) h (fun g _ => hh g)
    (fun g _ x => (bound g x).1) hb k
    (fun x hx => div x ⟨hK (hreach hx).1,(hreach hx).2⟩)
  refine folding u T hT (hD.inter hY) ?_ (Nat.mul_lt_mul_of_pos_right strict hC) t
  intro y hy
  obtain ⟨hyD,hyY⟩ := hreach hy
  obtain ⟨g,hg,x,hx,rfl⟩ := Set.mem_smul.mp (cover (hK hyD))
  exact Set.mem_smul.mpr ⟨g,hg,x,⟨hx,hinv g hg x hyY⟩,rfl⟩

end BorelEquidecomposition
