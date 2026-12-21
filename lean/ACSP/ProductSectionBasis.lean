import ACSP.FirstSpaceProjection
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A basis of functions on the inverse image of an affine open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

open TensorProduct ACSP.TwoLines.FiniteKernel

theorem pushout_basis {S T : CommRingCat.{0}} (b : Basis I k A)
    (i : CommRingCat.of k ⟶ S) (l : S ⟶ T) (r : CommRingCat.of A ⟶ T)
    (sq : IsPushout i (CommRingCat.ofHom (algebraMap k A)) l r) :
    Function.Bijective (fun c : I → S => ∑ j, l (c j) * r (b j)) := by
  let _ := i.hom.toAlgebra
  let h := CommRingCat.isPushout_tensorProduct k S A
  let e := h.isoIsPushout _ _ sq
  have left (x : S) : e.hom (x ⊗ₜ[k] (1:A)) = l x :=
    congrArg (fun m : S ⟶ T => m x) (h.inl_isoIsPushout_hom _ _ sq)
  have right (y : A) : e.hom ((1:S) ⊗ₜ[k] y) = r y :=
    congrArg (fun m : CommRingCat.of A ⟶ T => m y) (h.inr_isoIsPushout_hom _ _ sq)
  have tm (x : S) (y : A) : e.hom (x ⊗ₜ[k] y) = l x * r y := by
    rw [← left,← right,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have eq : (fun c : I → S => ∑ j, l (c j) * r (b j)) =
      e.hom.hom ∘ (b.baseChange S).equivFun.symm := by
    funext c
    rw [Function.comp_apply,Basis.equivFun_symm_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Basis.baseChange_apply,smul_tmul',smul_eq_mul,mul_one]
    exact (tm _ _).symm
  rw [eq]
  exact e.commRingCatIsoToRingEquiv.bijective.comp (b.baseChange S).equivFun.symm.bijective

end
end ACSP.Inversion.ProjectivePair.Cech
