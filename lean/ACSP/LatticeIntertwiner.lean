import ACSP.IntegralModelReduction
import ACSP.AxisIrreducible

/-! # A nonzero residual map between any two stable lattices -/
namespace ACSP.Hecke
open Matrix OddDivision TwoLines
open scoped Matrix
noncomputable section
variable {G k K : Type} [Group G] [TopologicalSpace G] [Field k]
    [NormedField K] [IsUltrametricDist K] {π : G →* GL (Fin 2) K}

/-- Divide the basis change by one of its entries of largest norm. -/
theorem primitive_matrix (B : GL (Fin 2) K) :
    ∃ (c : K) (A : Two (order K)), (order K).subtype.mapMatrix A = c • B.val ∧
      ∃ i j, A i j = 1 := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 2 × Fin 2)) (fun p => ‖B.val p.1 p.2‖) Finset.univ_nonempty
  have le (r s : Fin 2) : ‖B.val r s‖ ≤ ‖B.val i j‖ := h (r,s) (Finset.mem_univ _)
  have nz : B.val i j ≠ 0 := by
    intro z
    apply B.ne_zero
    ext r s
    have l := le r s
    rwa [z,norm_zero,norm_le_zero_iff] at l
  have small (r s : Fin 2) : B.val r s / B.val i j ∈ order K := by
    change ‖B.val r s / B.val i j‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr nz)]
    exact le r s
  refine ⟨(B.val i j)⁻¹,Matrix.of (fun r s => ⟨_,small r s⟩),?_,i,j,
    Subtype.ext (div_self nz)⟩
  ext r s
  change B.val r s / B.val i j = (B.val i j)⁻¹ * B.val r s
  rw [div_eq_mul_inv,mul_comm]

theorem IntegralModel.intertwiner (M N : IntegralModel π) (σ : order K →+* k) :
    ∃ A : Two k, A ≠ 0 ∧ ∀ g, A * ((M.τ g).val.map σ) = ((N.τ g).val.map σ) * A := by
  obtain ⟨c,A,eq,i,j,one⟩ := primitive_matrix (N.b⁻¹ * M.b)
  have comm (g : G) : A * (M.τ g).val = (N.τ g).val * A := by
    have inj : Function.Injective ((order K).subtype.mapMatrix :
        Two (order K) → Two K) := by
      intro X Y e
      exact Matrix.ext fun r s => Subtype.ext (congrArg (fun a => a r s) e)
    apply inj
    rw [map_mul,map_mul,M.conj,N.conj,eq,Matrix.smul_mul,Matrix.mul_smul,
      ← Units.val_mul,← Units.val_mul]
    congr 2
    group
  refine ⟨σ.mapMatrix A,?_,fun g => ?_⟩
  · intro z
    have e : σ (A i j) = 0 := congrArg (fun X : Two k => X i j) z
    rw [one,map_one] at e
    exact one_ne_zero e
  · simpa only [map_mul,RingHom.mapMatrix_apply] using congrArg σ.mapMatrix (comm g)

end
end ACSP.Hecke
