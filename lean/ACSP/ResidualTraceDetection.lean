import ACSP.IntegralModelReduction
import ACSP.IrreducibleLattices
import ACSP.OneSimpleTrace

/-! # A simple reduction makes the trace pairing detect the kernel -/
namespace ACSP.Hecke
open Matrix OddDivision TwoLines
open scoped Matrix
noncomputable section
variable {G k K : Type} [Group G] [TopologicalSpace G] [Field k]
    [NormedField K] [IsUltrametricDist K] {π : G →* GL (Fin 2) K}

/-- Divide a nonzero matrix by one of its entries of largest norm. -/
theorem primitive_nonzero (B : Two K) (ne : B ≠ 0) :
    ∃ (c : K) (A : Two (order K)), (order K).subtype.mapMatrix A = c • B ∧
      ∃ i j, A i j = 1 := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 2 × Fin 2)) (fun p => ‖B p.1 p.2‖) Finset.univ_nonempty
  have le (r s : Fin 2) : ‖B r s‖ ≤ ‖B i j‖ := h (r,s) (Finset.mem_univ _)
  have nz : B i j ≠ 0 := by
    intro z
    apply ne
    ext r s
    have l := le r s
    rwa [z,norm_zero,norm_le_zero_iff] at l
  have small (r s : Fin 2) : B r s / B i j ∈ order K := by
    change ‖B r s / B i j‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr nz)]
    exact le r s
  refine ⟨(B i j)⁻¹,Matrix.of (fun r s => ⟨_,small r s⟩),?_,i,j,
    Subtype.ext (div_self nz)⟩
  ext r s
  change B r s / B i j = (B i j)⁻¹ * B r s
  rw [div_eq_mul_inv,mul_comm]

open Module LinearMap Representation
open scoped MonoidAlgebra

omit [TopologicalSpace G] in
theorem trace_annihilator {ρ : G →* GL (Fin 2) k} [IsAlgClosed k]
    (irr : (linear ρ).IsIrreducible) (A : Two k)
    (h : ∀ g, (A * (ρ g).val).trace = 0) : A = 0 := by
  classical
  let V := Fin 2 → k
  let T := Matrix.toLin' A
  have full : Function.Surjective (linear ρ).asAlgebraHom :=
    SimpleTrace.full_action (k := k) (R := k[G]) (V := (linear ρ).asModule)
  have tr (a : k[G]) : LinearMap.trace k V (T * (linear ρ).asAlgebraHom a) = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [asAlgebraHom_of]
      change LinearMap.trace k (Fin 2 → k) (Matrix.toLin' A ∘ₗ Matrix.toLin' (ρ g).val) = 0
      rw [← Matrix.toLin'_mul,Matrix.trace_toLin'_eq,h]
    | add a b ha hb => rw [map_add,mul_add,map_add,ha,hb,zero_add]
    | smul c a ha => rw [map_smul,mul_smul_comm,map_smul,ha,smul_zero]
  apply Matrix.toLin'.injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  change T x = 0
  by_contra bad
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k bad
  obtain ⟨a,ha⟩ := full (f.smulRight x)
  have zero := tr a
  rw [ha,show T * f.smulRight x = f.smulRight (T x) by
    apply LinearMap.ext
    intro y
    exact map_smul T (f y) x,LinearMap.trace_smulRight] at zero
  exact hf zero

end
end ACSP.Hecke
