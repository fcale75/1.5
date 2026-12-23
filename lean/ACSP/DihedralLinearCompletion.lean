import ACSP.AffineCompletion
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Extension of a linear action over an algebraic extension of a finite field -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Group.FG Γ] [FiniteDimensional k V]

include F in
theorem finite_linear (ρ : Γ →* V ≃ₗ[k] V) : Finite ρ.range := by
  classical
  let I := Fin (Module.finrank k V)
  let B := Module.finBasis k V
  let m (g : V ≃ₗ[k] V) : Matrix I I k := LinearMap.toMatrix B B g.toLinearMap
  have mul (g h : V ≃ₗ[k] V) : m (g*h) = m g * m h :=
    LinearMap.toMatrix_comp B B B g.toLinearMap h.toLinearMap
  have one : m 1 = 1 := LinearMap.toMatrix_one B
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  let U := S ∪ (fun g : Γ => g⁻¹) '' S
  have : Finite U := fin.union (fin.image _)
  let a (x : U × I × I) := m (ρ x.1.val) x.2.1 x.2.2
  let L := IntermediateField.adjoin F (Set.range a)
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have : Finite L := Module.finite_of_finite F
  let good (g : V ≃ₗ[k] V) := ∀ i j, m g i j ∈ L
  have start (x : Γ) (h : x ∈ U) : good (ρ x) :=
    fun i j => IntermediateField.subset_adjoin F _ ⟨(⟨x,h⟩,i,j),rfl⟩
  have product {g h} (a : good g) (b : good h) : good (g*h) := by
    intro i j
    rw [mul,Matrix.mul_apply]
    exact L.sum_mem fun t _ => L.mul_mem (a _ t) (b t _)
  have both (x : Γ) : good (ρ x) ∧ good (ρ x⁻¹) := by
    have hx : x ∈ Subgroup.closure S := gen.symm ▸ Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨start x (Or.inl hx),start _ (Or.inr ⟨x,hx,rfl⟩)⟩
    | one =>
      rw [inv_one,map_one,and_self]
      intro i j
      rw [one,Matrix.one_apply]
      split <;> simp
    | mul x y _ _ a b =>
      rw [mul_inv_rev,map_mul,map_mul]
      exact ⟨product a.1 b.1,product b.2 a.2⟩
    | inv x _ a => rw [inv_inv]; exact a.symm
  have mem (x : ρ.range) : good x.val := by
    obtain ⟨_,y,rfl⟩ := x
    exact (both y).1
  let j (x : ρ.range) (i t : I) : L := ⟨_,mem x i t⟩
  apply Finite.of_injective j
  intro x y eq
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.toMatrix B B).injective
  exact Matrix.ext fun i t => congrArg (fun f : I → I → L => (f i t).val) eq

include F in
theorem linear_extension (ρ : Γ →* V ≃ₗ[k] V) :
    ∃ φ : Hat Γ →* V ≃ₗ[k] V, IsLocallyConstant φ ∧
      ∀ x, φ (inclusion Γ x) = ρ x := by
  have := finite_linear F ρ
  let _ : TopologicalSpace ρ.range := ⊥
  have : DiscreteTopology ρ.range := ⟨rfl⟩
  have : CompactSpace ρ.range := isCompact_univ_iff.mp Set.finite_univ.isCompact
  let q := hatMap ρ.rangeRestrict
  have lc : IsLocallyConstant q := (IsLocallyConstant.iff_continuous _).mpr
    (hatMap_continuous ρ.rangeRestrict)
  exact ⟨ρ.range.subtype.comp q,lc.comp Subtype.val,
    fun x => congrArg Subtype.val (hatMap_apply ρ.rangeRestrict x)⟩

end
end ACSP.Arithmetic.Dihedral
