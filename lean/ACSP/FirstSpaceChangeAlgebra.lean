import ACSP.CechCompositeIso
import ACSP.FirstSpaceScalarExtension

/-! # Pullback of the product line bundle along a map of test algebras -/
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

variable {B : Type} [CommRing B] [Algebra k B] (b : B →ₐ[k] k)
    (hA : affineAcyclic (C.scalarLine A)) (hB : affineAcyclic (C.scalarLine B))
    (i : A →ₐ[k] B)

def alongAlgebra : pullback C.p (base k B).hom ⟶ pullback C.p (base k A).hom :=
  pullback.lift (pullback.fst C.p (base k B).hom)
    (pullback.snd C.p (base k B).hom ≫ (change i).left) (by
      rw [Category.assoc,Over.w,pullback.condition])

theorem along_fst : C.alongAlgebra i ≫ pullback.fst C.p (base k A).hom =
    pullback.fst C.p (base k B).hom := pullback.lift_fst _ _ _

theorem along_snd : C.alongAlgebra i ≫ pullback.snd C.p (base k A).hom =
    pullback.snd C.p (base k B).hom ≫ (change i).left := pullback.lift_snd _ _ _

def alongMap : Map (C.overAlgebra a hA) (C.overAlgebra b hB) :=
  ⟨C.alongAlgebra i,by
    change _ ≫ pullback.fst C.p (base k A).hom ≫ C.p = pullback.fst C.p (base k B).hom ≫ C.p
    rw [← Category.assoc,C.along_fst],alongSection (compositePull C.L (C.along_fst i))⟩

theorem compositePull_refl {Z : Scheme.{0}} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h) :
    compositeIso e (Iso.refl ((Scheme.Modules.pullback f).obj L))
      (compositePull L e) = Iso.refl ((Scheme.Modules.pullback h).obj L) := by
  ext1
  simp [compositeIso]

theorem along_triangle :
    Map.composite (C.fromBase a hA) (C.alongMap a b hA hB i) (C.fromBase b hB) := by
  refine ⟨C.along_fst i,?_⟩
  have eq : compositeIso (C.along_fst i) (Iso.refl (C.scalarLine A))
      (compositePull C.L (C.along_fst i)) = Iso.refl (C.scalarLine B) := by
    exact compositePull_refl (C.along_fst i)
  exact (composite_along (C.along_fst i) (Iso.refl (C.scalarLine A))
    (compositePull C.L (C.along_fst i))).trans (congrArg alongSection eq)

theorem sections_change {Y Z : Scheme.{0}} (r : Y ⟶ Spec (CommRingCat.of A))
    (s : Z ⟶ Spec (CommRingCat.of B)) (u : Z ⟶ Y)
    (e : u ≫ r = s ≫ Spec.map (CommRingCat.ofHom i.toRingHom)) :
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ r.appTop) ≫ u.appTop =
      CommRingCat.ofHom i.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ s.appTop := by
  rw [Category.assoc,← Scheme.Hom.comp_appTop,e,Scheme.Hom.comp_appTop,
    ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]

theorem along_scalars :
    (C.alongMap a b hA hB i).overRing (C.fromScalars a hA) (C.fromScalars b hB) i := by
  intro z
  have h := sections_change i (pullback.snd C.p (base k A).hom)
    (pullback.snd C.p (base k B).hom) (C.alongAlgebra i) (C.along_snd i)
  exact congrArg (fun g : CommRingCat.of A ⟶ Γ(pullback C.p (base k B).hom,⊤) => g.hom z) h

end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
