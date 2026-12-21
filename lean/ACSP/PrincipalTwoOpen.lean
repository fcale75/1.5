import ACSP.TwoPrincipal
import ACSP.FullLayerMatrices

/-! # Openness and normalization of a principal subgroup of GL₂ -/
namespace ACSP.Picard.GLTwo
open Matrix
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] {O : Subring K} {b : O} (good : InvertibleLevel b)

theorem normalize (h : GL (Fin 2) O) :
    integral O h ∈ Subgroup.normalizer (principal b good : Set (GL (Fin 2) K)) := by
  have mem (g : GL (Fin 2) O) (x : GL (Fin 2) K) (hx : x ∈ principal b good) :
      (integral O g)⁻¹ * x * integral O g ∈ principal b good := by
    obtain ⟨X,hX⟩ := hx
    refine ⟨g.inv * X * g.val,?_⟩
    rw [← map_inv,Units.val_mul,Units.val_mul,hX]
    change O.subtype.mapMatrix g.inv * _ * O.subtype.mapMatrix g.val = _
    rw [entry,entry,← map_mul,← map_mul,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,g.inv_val,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [Subgroup.mem_normalizer_iff'']
  intro x
  refine ⟨mem h x,fun hx => ?_⟩
  simpa [mul_assoc] using mem h⁻¹ _ hx

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem opened (op : IsOpen (O : Set K)) (nz : b.val ≠ 0) :
    IsOpen (principal b good : Set (GL (Fin 2) K)) := by
  let f := fun A : GL (Fin 2) K => b.val⁻¹ • (A.val - 1)
  have eq : (principal b good : Set (GL (Fin 2) K)) = ⋂ i, ⋂ j, {A | f A i j ∈ O} := by
    ext A
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X,hX⟩ i j
      unfold f
      rw [hX,entry_val,add_sub_cancel_left,inv_smul_smul₀ nz]
      exact (X i j).property
    intro h
    let X : Bin O := of fun i j => ⟨_,h i j⟩
    refine ⟨X,?_⟩
    rw [entry_val,show O.subtype.mapMatrix X = f A from rfl]
    unfold f
    rw [smul_inv_smul₀ nz,add_sub_cancel]
  rw [eq]
  have ct : Continuous f := continuous_const_smul _ |>.comp (Units.continuous_val.sub continuous_const)
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    op.preimage (ct.matrix_elem i j)

end
end ACSP.Picard.GLTwo
