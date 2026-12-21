import ACSP.SiegelDilation
import ACSP.BorelGenerators

/-! # A homomorphism from the symplectic group is measurable if it is so on the upper shears -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

open TopologicalSpace Generation
local notation "S" => symmetricSpace I K
local notation "H" => GroupSp I K

variable [TopologicalSpace K] [IsTopologicalRing K]

omit [IsTopologicalRing K] in
theorem upperShear_continuous : Continuous (upperShear (I := I) (K := K)) := by
  apply Continuous.subtype_mk
  exact continuous_const.matrix_fromBlocks continuous_subtype_val continuous_const continuous_const

theorem symplectic_topology : IsTopologicalGroup H where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
      continuous_const

variable [PolishSpace K]

omit [IsTopologicalRing K] [DecidableEq I] in
theorem symmetric_polish : PolishSpace (S) := by
  have : PolishSpace (Matrix I I K) := inferInstanceAs (PolishSpace (I → I → K))
  have h : IsClosed (S : Set (Matrix I I K)) :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  exact h.polishSpace

omit [IsTopologicalRing K] in
theorem symplectic_second : SecondCountableTopology H := by
  have : SecondCountableTopology (Matrix (I ⊕ I) (I ⊕ I) K) :=
    inferInstanceAs (SecondCountableTopology ((I ⊕ I) → (I ⊕ I) → K))
  exact (show Topology.IsEmbedding (Subtype.val : H → Matrix (I ⊕ I) (I ⊕ I) K) from
    Topology.IsEmbedding.subtypeVal).secondCountableTopology

variable [MeasurableSpace (GroupSp I K)] [BorelSpace (GroupSp I K)] {E : Type} [Group E]
    [MeasurableSpace E] [MeasurableMul₂ E] [MeasurableInv E]

theorem measurable_of_shears (φ : H →* E)
    (m : @Measurable (S) E (borel (S)) _ (φ ∘ upperShear)) : Measurable φ := by
  have : SecondCountableTopology H := symplectic_second
  have : IsTopologicalGroup H := symplectic_topology
  have : PolishSpace (S) := symmetric_polish
  let : MeasurableSpace (S) := borel (S)
  have : BorelSpace (S) := ⟨rfl⟩
  let f : Bool × (S) → H := fun z => if z.1 then upperShear z.2 else bottomScalar I 1
  have mf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro a
    cases a
    · exact measurable_const
    exact upperShear_continuous.measurable
  have mφ : Measurable (φ ∘ f) := by
    apply measurable_from_prod_countable_right
    intro a
    cases a
    · change Measurable (fun _ : S => φ (bottomScalar I 1))
      exact measurable_const
    exact m
  apply measurable_of_generators φ («S» := Set.range f) _ _
    ⟨_,inferInstance,inferInstance,f,rfl,mf,mφ⟩
  · exact ⟨(true,0),upper_zero⟩
  intro A h
  apply one_lower _ (one_ne_zero : (1:K) ≠ 0) (h ⟨(false,0),rfl⟩)
  exact fun B hb => h ⟨(true,⟨B,hb⟩),rfl⟩

end
end ACSP.Sp

