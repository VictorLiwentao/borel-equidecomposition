module

public import BorelEquidecomposition.Partition
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Section 2. Explicit interfaces to the analytic and matching results.
None of the three interfaces below is registered as an axiom. -/
@[expose] public section

namespace BorelEquidecomposition
open MeasureTheory Set
open scoped Pointwise ENNReal

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- The measure-theoretic matching input needed from Lyons–Nazarov in the
form used by Grabowski–Máthé–Pikhurko. The graph is the finite orbit graph. -/
def MatchingPrinciple (μ : Measure X) : Prop :=
  ∀ (W : Finset G) (A B : Set X), (∀ g ∈ W, g⁻¹ ∈ W) →
    MeasurableSet A → MeasurableSet B → 0 < μ A → μ A ≠ ∞ → μ A = μ B →
    NeighbourExpansion μ W A B → NeighbourExpansion μ W B A →
    ConullMatch μ W A B

variable [MetricSpace X]

def ExpansionPrinciple (μ : Measure X) : Prop :=
  ∀ P : Set X, IsCompact P → (interior P).Nonempty → DomainExpansion G μ P

def AbsorptionPrinciple (μ : Measure X) : Prop :=
  ∀ P U : Set X, IsCompact P → IsOpen U → U.Nonempty → ∃ F : Finset G, Absorbs μ F P U

def UniformConclusion (μ : Measure X) : Prop :=
  ∀ (P : Set X) (T : Finset G), IsCompact P → (interior P).Nonempty →
    ∃ W : Finset G, ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      A ⊆ P → B ⊆ P → P ⊆ motions T A → P ⊆ motions T B → μ A = μ B →
      Partition W A B

/-- The quantifiers put the finite list outside both set variables. -/
def UniformBalls (μ : Measure X) : Prop :=
  ∀ (P : Set X) (ρ : ℝ), IsCompact P → (interior P).Nonempty → 0 < ρ →
    ∃ W : Finset G, ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      A ⊆ P → B ⊆ P → (∃ a, Metric.ball a ρ ⊆ A) → (∃ b, Metric.ball b ρ ⊆ B) →
      μ A = μ B → Partition W A B

variable {G} [BorelSpace X] [SecondCountableTopology X] [ContinuousConstSMul G X]
  {μ : Measure X} [Measure.IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]
  [SMulInvariantMeasure G X μ]

/-- Theorem B reduced to the three stated inputs. -/
theorem uniform_of_inputs
    (rigid : ∀ g t : G, g ≠ t → interior {x : X | g • x = t • x} = ∅)
    (expansion : ExpansionPrinciple G μ) (matching : MatchingPrinciple G μ)
    (absorption : AbsorptionPrinciple G μ) : UniformConclusion G μ := by
  classical
  intro P T hp hi
  obtain ⟨U,uo,un,us,sep⟩ := disjoint_open T hi rigid
  obtain ⟨F,hF⟩ := absorption P U hp uo un
  have pos : 0 < μ P := (isOpen_interior.measure_pos μ hi).trans_le (measure_mono interior_subset)
  obtain ⟨W,sym,hW⟩ := uniform_expansion μ P T hp.measurableSet pos hp.measure_lt_top.ne
    (expansion P hp hi)
  refine ⟨W ∪ (T⁻¹ * F ∪ (T⁻¹ * F)⁻¹),?_⟩
  intro A B ha hb ap bp ca cb eq
  obtain ⟨pa,fa,ba⟩ := hW B A bp ap ca
  have ab := (hW A B ap bp cb).2.2
  have hm := matching W A B sym ha hb pa fa eq ab ba
  exact (repair ha hb ap bp ca cb us sep hF hm).partition ha

end BorelEquidecomposition
