import ACSP.DihedralSurfaceLine
import ACSP.EvaluationComparison

/-! # Two independent classes force the upper bound from the index theorem to be sharp -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {U M Z : Type} [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] (D : Evaluation k M Z)
    (j : (k × k) →ₗ[k] M)

include D

theorem ordinary_nonzero (inj : Function.Injective j) : Nontrivial Z := by
  by_contra! h
  have onto : Function.Surjective D.ι := by
    intro x
    have t : x ∈ D.π.ker := LinearMap.mem_ker.mpr (h.elim _ _)
    rw [D.exact] at t
    exact t
  let e := LinearEquiv.ofBijective D.ι ⟨D.inj,onto⟩
  have le := LinearMap.finrank_le_finrank_of_injective
    (f := e.symm.toLinearMap.comp j) (e.symm.injective.comp inj)
  simp [Module.finrank_prod] at le

theorem surface_dimension (inj : Function.Injective j) (r : U →ₗ[k] Z)
    (onto : Function.Surjective r)
    (bound : Nontrivial U → FiniteDimensional k U ∧ Module.finrank k U = 1) :
    Function.Bijective r ∧ Function.Bijective j := by
  have := ordinary_nonzero D j inj
  have nz : Nontrivial U := onto.nontrivial
  obtain ⟨fin,dim⟩ := bound nz
  have fz := Module.Finite.of_surjective r onto
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  have pos := Module.finrank_pos (R := k) (M := Z)
  have one : Module.finrank k Z = 1 := by omega
  let e : Z ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (by rw [one,Module.finrank_self])
  exact ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (dim.trans one.symm)).mpr onto,onto⟩,section_bijective D e.toLinearMap e.injective j inj⟩

end
end ACSP.Arithmetic.Dihedral
