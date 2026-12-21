import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Finite schemes over an affine base and their points -/
namespace ACSP.TwoLines.FiniteKernel
open AlgebraicGeometry CategoryTheory MonObj Opposite
open TensorProduct
open Algebra.TensorProduct (productMap)
noncomputable section
variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]

abbrev base (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R S))

def change (f : A →ₐ[R] B) : base R B ⟶ base R A :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op

theorem change_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    change (g.comp f) = change g ≫ change f :=
  (algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom g).op (CommAlgCat.ofHom f).op

def pointEquiv : (A →ₐ[R] B) ≃ (base R B ⟶ base R A) :=
  let E : (A →ₐ[R] B) ≃ (op (CommAlgCat.of R B) ⟶ op (CommAlgCat.of R A)) :=
    { toFun := fun f => (CommAlgCat.ofHom f).op
      invFun := fun f => f.unop.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  E.trans (algSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv

variable {H : Over (Spec (CommRingCat.of R))} (e : base R A ≅ H)

def points (B : Type) [CommRing B] [Algebra R B] :
    (A →ₐ[R] B) ≃ (base R B ⟶ H) :=
  (pointEquiv (R := R) (A := A) (B := B)).trans (Iso.homCongr (Iso.refl _) e)

theorem points_apply (f : A →ₐ[R] B) : points e B f = change f ≫ e.hom := by
  change 𝟙 _ ≫ change f ≫ e.hom = _
  rw [Category.id_comp]

theorem points_natural (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    points e C (g.comp f) = change g ≫ points e B f := by
  rw [points_apply,points_apply,change_comp,Category.assoc]

theorem coordinates [IsFinite H.hom] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A),
      Module.Finite R A ∧ Nonempty (base R A ≅ H) := by
  obtain ⟨B,⟨i⟩⟩ := essImage_algSpec.mpr (isAffine_of_isAffineHom H.hom)
  refine ⟨B.unop,inferInstance,inferInstance,?_,⟨i⟩⟩
  have iso : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have fin : IsFinite ((algSpec (CommRingCat.of R)).obj B).hom := by
    rw [← Over.w i.hom]
    infer_instance
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff
    (CommRingCat.ofHom (algebraMap R B.unop))).mp fin)

end
end ACSP.TwoLines.FiniteKernel
