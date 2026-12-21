import ACSP.PolarKernelCoordinates

/-! # Addition on the polarization kernel over all test algebras -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y) [IsMonHom φ]
namespace KernelCoordinates

variable (A : Type) [CommRing A] [Algebra k A]

def kernelPoints : Subgroup (base k A ⟶ X) where
  carrier := {x | x ≫ φ = 1}
  one_mem' := one_comp _
  mul_mem' := by
    intro x y hx hy
    change _ ≫ φ = 1 at hx hy ⊢
    rw [mul_comp,hx,hy,_root_.one_mul]
  inv_mem' := by
    intro x hx
    change _ ≫ φ = 1 at hx ⊢
    rw [GrpObj.inv_comp,hx,inv_one]

variable {φ} (D : KernelCoordinates φ)

def pointEquivalence : (D.R →ₐ[k] A) ≃ kernelPoints φ A where
  toFun t := ⟨points D.original A t ≫ equalizer.ι φ 1, by
    change _ ≫ φ = 1
    rw [Category.assoc,equalizer.condition,comp_one,comp_one]⟩
  invFun x := (points D.original A).symm
    (equalizer.lift x.val (x.property.trans (comp_one x.val).symm))
  left_inv t := by
    apply (points D.original A).injective
    rw [Equiv.apply_symm_apply]
    apply (cancel_mono (equalizer.ι φ 1)).mp
    rw [equalizer.lift_ι]
  right_inv x := by
    apply Subtype.ext
    change points D.original A _ ≫ equalizer.ι φ 1 = _
    rw [Equiv.apply_symm_apply,equalizer.lift_ι]

variable {A} {B : Type} [CommRing B] [Algebra k B]

def pullPoint (φ : X ⟶ Y) [IsMonHom φ] (f : A →ₐ[k] B) :
    kernelPoints φ A →* kernelPoints φ B where
  toFun t := ⟨change f ≫ t.val,by
    change (change f ≫ t.val) ≫ φ = 1
    rw [Category.assoc,show t.val ≫ φ = 1 from t.property,comp_one]⟩
  map_one' := Subtype.ext (comp_one _)
  map_mul' x y := Subtype.ext (comp_mul _ _ _)

theorem natural (t : D.R →ₐ[k] A) (f : A →ₐ[k] B) :
    D.pointEquivalence B (f.comp t) = pullPoint φ f (D.pointEquivalence A t) := by
  apply Subtype.ext
  change points D.original B (f.comp t) ≫ _ = change f ≫ points D.original A t ≫ _
  rw [points_natural,Category.assoc]

def delta : D.R →ₐ[k] D.R ⊗[k] D.R :=
  (D.pointEquivalence _).symm
    (D.pointEquivalence _ includeLeft * D.pointEquivalence _ includeRight)

theorem add_points (x y : D.R →ₐ[k] A) :
    D.pointEquivalence A ((productMap x y).comp D.delta) =
      D.pointEquivalence A x * D.pointEquivalence A y := by
  rw [D.natural,delta,Equiv.apply_symm_apply,map_mul,← D.natural,← D.natural,
    Algebra.TensorProduct.productMap_left,Algebra.TensorProduct.productMap_right]

end KernelCoordinates
end
end ACSP.Inversion
