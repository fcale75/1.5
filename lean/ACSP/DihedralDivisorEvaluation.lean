import ACSP.DihedralSurfaceBasis
import ACSP.DihedralDivisorSections

/-! # The section of the divisor spans by the dimension bound on ordinary cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 2000000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _) (b : C)

theorem PicardSystem.eval_zero_of_not_injective
    (h : ¬ Function.Injective (Q.forgetPoint rat b)) (w : Sections p (Q.rep b) ⊤) :
    Q.evalSections rat b w = 0 := by
  by_contra ne
  apply h
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have m := LinearMap.mem_ker.mpr hx
  rw [Q.exact_forget] at m
  obtain ⟨c,rfl⟩ := m
  apply LinearMap.mem_ker.mp
  rw [Q.exact_value]
  exact ⟨(c / Q.evalSections rat b w) • w,by
    rw [_root_.map_smul,smul_eq_mul,div_mul_cancel₀ c ne]⟩

end
end ACSP.Inversion.ProjectivePair.Cech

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
    [AddCommGroup Z] [Module k Z]

theorem forget_not_injective (j : (k × k) →ₗ[k] M) (inj : Function.Injective j)
    (r : U →ₗ[k] Z) (onto : Function.Surjective r)
    (bound : Nontrivial U → FiniteDimensional k U ∧ Module.finrank k U = 1)
    (f : M →ₗ[k] Z) : ¬ Function.Injective f := by
  intro hf
  have hj : Function.Injective (f.comp j) := hf.comp inj
  have nz : Nontrivial Z := hj.nontrivial
  obtain ⟨fin,dim⟩ := bound onto.nontrivial
  have := Module.Finite.of_surjective r onto
  have le := (LinearMap.finrank_le_finrank_of_injective hj).trans
    (LinearMap.finrank_le_finrank_of_surjective onto)
  simp [Module.finrank_prod,dim] at le

end
end ACSP.Arithmetic.Dihedral
