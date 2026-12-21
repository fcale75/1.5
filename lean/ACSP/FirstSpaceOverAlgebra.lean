import ACSP.AffineProductAtlas

/-! # The line bundle and scalar action on the product with an affine scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace FirstSpace
open ACSP.TwoLines.FiniteKernel CategoryTheory.Limits
variable (C : FirstSpace k) (a : A →ₐ[k] k)
abbrev scalarLine (C : FirstSpace k) (A : Type) [CommRing A] [Algebra k A] :=
  (Scheme.Modules.pullback (pullback.fst C.p (base k A).hom)).obj C.L

def fibre : C.X ⟶ pullback C.p (base k A).hom :=
  pullback.lift (𝟙 C.X) (C.p ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) (by
    change 𝟙 _ ≫ C.p = (C.p ≫ Spec.map _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))
    have eq : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom a.toRingHom =
        𝟙 (CommRingCat.of k) := by
      ext x
      exact a.commutes x
    rw [Category.assoc,← Spec.map_comp,eq,Spec.map_id,Category.comp_id,Category.id_comp])

theorem fibre_section : C.fibre a ≫ (pullback.fst C.p (base k A).hom) = 𝟙 _ := pullback.lift_fst _ _ _

theorem projection_affine (A : Type) [CommRing A] [Algebra k A] :
    IsAffineHom (pullback.fst C.p (base k A).hom) := by
  have : IsAffine (base k A).left := isAffine_Spec _
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback C.p (base k A).hom).flip inferInstance

variable (van : affineAcyclic ((C.scalarLine A)))

def overAlgebra (van : affineAcyclic ((C.scalarLine A))) : FirstSpace k :=
  let _ := C.projection_affine A
  { X := pullback C.p (base k A).hom
    p := (pullback.fst C.p (base k A).hom) ≫ C.p
    L := (C.scalarLine A)
    s := 𝟙 _
    o := C.fibre a C.o
    D := C.inverseAtlas (C.fibre_section a)
    van := van }

def fromBase : Map C (C.overAlgebra a van) :=
  ⟨pullback.fst C.p (base k A).hom,rfl,alongSection (Iso.refl _)⟩

theorem scalar_compat (u : Y ⟶ Spec (CommRingCat.of A)) :
    CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ u.appTop =
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (u ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k A))).appTop := by
  rw [← Category.assoc,Scheme.ΓSpecIso_inv_naturality,Category.assoc,Scheme.Hom.comp_appTop]

def fromScalars : Coefficients (C.overAlgebra a van) A where
  sections := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (pullback.snd C.p (base k A).hom).appTop).hom
  extendsK x := by
    have eq : CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd C.p (base k A).hom).appTop = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ((pullback.fst C.p (base k A).hom) ≫ C.p).appTop := by
      rw [pullback.condition]
      exact scalar_compat (k := k) (A := A) (pullback.snd C.p (base k A).hom)
    exact congrArg (fun g : CommRingCat.of k ⟶ Γ(pullback C.p (base k A).hom,⊤) => g.hom x) eq

theorem second_projection : (C.fromScalars a van).projection.left = (pullback.snd C.p (base k A).hom) := by
  change (C.fromScalars a van).toAffine = (pullback.snd C.p (base k A).hom)
  have : IsAffine (base k A).left := isAffine_Spec _
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of A)).inv).mp
  rw [Coefficients.on_functions]
  rfl

end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
