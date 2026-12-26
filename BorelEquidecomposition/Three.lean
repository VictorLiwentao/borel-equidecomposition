module

public import BorelEquidecomposition.SphericalReduction
public import BorelEquidecomposition.AngularTV
public import BorelEquidecomposition.AngularEnergy

/-! The Euclidean theorem in dimension three from the classical
Margulis–Sullivan–Drinfeld spectral gap statement on the two-sphere. -/
@[expose] public section
namespace BorelEquidecomposition.Angular
open MeasureTheory Set

def SphereGap : Prop :=
  ∃ Q : Finset Rot, Q.Nonempty ∧ ∃ κ : ℝ, 0 < κ ∧ EnergyGap Q κ

theorem SphereGap.tv (h : SphereGap) : SphericalTV := by
  obtain ⟨Q,hn,κ,hk,he⟩ := h
  exact ⟨Q,hn,κ,hk,angular_tv hk he.indicator⟩

theorem SphereGap.gap (h : SphereGap) :
    FixedGap (Direct 3) (volume : Measure E) := h.tv.gap

theorem SphereGap.shell_expansion (h : SphereGap) :
    DomainExpansion (Direct 3) volume shell := h.tv.shell_expansion

theorem SphereGap.uniform (h : SphereGap) :
    UniformConclusion (Direct 3) (volume : Measure E) := h.tv.uniform

theorem SphereGap.classification (h : SphereGap)
    {A B : Set E} (ha : MeasurableSet A) (hb : MeasurableSet B) (da : Domain (Direct 3) A) :
    (∃ W : Finset (Direct 3), Partition W A B) ↔
      Domain (Direct 3) B ∧ volume A = volume B :=
  Euclidean.classification_of_inputs le_rfl h.gap h.tv.expansion ha hb da

theorem SphereGap.three (h : SphereGap)
    (A B : Set E) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B)
    (oa : (interior A).Nonempty) (ob : (interior B).Nonempty)
    (eq : volume A = volume B) :
    ∃ W : Finset (Direct 3), Partition W A B :=
  h.tv.three A B ha hb ba bb oa ob eq

end BorelEquidecomposition.Angular
