import ACSP.DihedralOrderDensity
import ACSP.DihedralCompletedOrder

/-! # Identification of the completed order with the full integral matrix ring -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates


theorem continuous_scalarMatrix : Continuous (scalarMatrix p) :=
  continuous_id.matrix_map (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val)

theorem embedding_scalarMatrix : IsClosedEmbedding (scalarMatrix p) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  exact continuous_scalarMatrix.isClosedEmbedding scalarMatrix_injective

variable {r : ℕ} {A : AuxiliaryOrder D r} [Fact A.p.Prime]
    (T : AuxiliaryOrder.IntegralSplit A) (Y : SplitChart B v A.p)
    (agree : ∀ x : A.S, scalarMatrix A.p (T.matrix x) = Y.rational x)
local notation "M" => Matrix (Fin 2) (Fin 2) ℤ_[A.p]

include agree in
theorem completed_split (x : Dᵥ) :
    x ∈ completedOrder B v A.S ↔ ∃ m : M, scalarMatrix A.p m = Y.δ x := by
  have im : Y.δ '' (localMap B v '' (A.S : Set D)) = Set.range (scalarMatrix A.p ∘ T.matrix) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨⟨y,hy⟩,agree ⟨y,hy⟩⟩
    rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,y.property,rfl⟩,(agree y).symm⟩
  let e : B.completed v ≃ₜ Matrix (Fin 2) (Fin 2) ℚ_[A.p] :=
    ⟨Y.δ.toEquiv,Y.ct,Y.ci⟩
  change x ∈ closure (localMap B v '' (A.S : Set D)) ↔ Y.δ x ∈ Set.range (scalarMatrix A.p)
  rw [e.isEmbedding.closure_eq_preimage_closure_image,Set.mem_preimage]
  change Y.δ x ∈ closure (Y.δ '' _) ↔ _
  rw [im,Set.range_comp]
  constructor
  · intro hx
    exact closure_minimal (Set.image_subset_range _ (Set.range T.matrix))
      (embedding_scalarMatrix (p := A.p)).isClosed_range hx
  rintro ⟨m,hm⟩
  rw [← hm]
  have sub : closure (Set.range T.matrix) ⊆
      scalarMatrix A.p ⁻¹' closure (scalarMatrix A.p '' Set.range T.matrix) :=
    closure_minimal (fun z hz => subset_closure (Set.mem_image_of_mem _ hz))
      (isClosed_closure.preimage continuous_scalarMatrix)
  exact sub (T.dense m)

end Coordinates
end
end ACSP.Hermitian.Orders
