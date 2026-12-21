import ACSP.FiniteKernelPoints

/-! # Addition of points over any algebra from the group law on a scheme

The universal pair of points over the tensor square gives the
comultiplication by taking its product in the group of points. -/
namespace ACSP.TwoLines.FiniteKernel
open AlgebraicGeometry CategoryTheory MonObj
open TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight productMap_left productMap_right)
noncomputable section
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {H : Over (Spec (CommRingCat.of R))} [GrpObj H] (e : base R A ≅ H)

def comult : A →ₐ[R] A ⊗[R] A :=
  (points e (A ⊗[R] A)).symm
    (points e (A ⊗[R] A) includeLeft * points e (A ⊗[R] A) includeRight)

theorem comult_points (x y : A →ₐ[R] B) :
    points e B ((productMap x y).comp (comult e)) = points e B x * points e B y := by
  rw [points_natural,comult,Equiv.apply_symm_apply,MonObj.comp_mul,
    ← points_natural,← points_natural,productMap_left,productMap_right]

theorem comult_law (x y : base R B ⟶ H) :
    (productMap ((points e B).symm x) ((points e B).symm y)).comp (comult e) =
      (points e B).symm (x * y) := by
  apply (points e B).injective
  rw [comult_points,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [GrpObj H] in
theorem points_change (x : base R B ⟶ H) (g : B ≃ₐ[R] B) :
    g.toAlgHom.comp ((points e B).symm x) = (points e B).symm (change g.toAlgHom ≫ x) := by
  apply (points e B).injective
  rw [points_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end
end ACSP.TwoLines.FiniteKernel
