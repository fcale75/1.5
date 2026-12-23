import ACSP.AffineOrbitProjection

/-! # Quotient of an affine scheme by a free action of a finite group

The projection is finite étale and surjective. Every geometric fibre
is one orbit and invariant morphisms descend to the quotient.
-/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
variable {Y : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 1600000

namespace FreeRightAction
variable (D : FreeRightAction G Y)
local notation "B" => functions Y
local notation "A" => (fixed D.onRing : Type)

open Inversion.ProjectivePair.Cech.LocalFrameMap
variable [IsAffine Y.left] [Finite G]

theorem field_fiber {K : Type} [Field K] (x y : Spec (CommRingCat.of K) ⟶ Y.left)
    (eq : x ≫ D.projection = y ≫ D.projection) :
    ∃ g, x ≫ (D.d g).left = y := by
  let u := Spec.preimage (x ≫ Y.left.toSpecΓ)
  let v := Spec.preimage (y ≫ Y.left.toSpecΓ)
  let i := CommRingCat.ofHom (algebraMap A B)
  have hx : Spec.map u = x ≫ Y.left.toSpecΓ := Spec.map_preimage _
  have hy : Spec.map v = y ≫ Y.left.toSpecΓ := Spec.map_preimage _
  have e : i ≫ u = i ≫ v := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,hx,hy,Category.assoc,Category.assoc]
    exact eq
  obtain ⟨g,hg⟩ := same_orbit D.onRing D.ring_free u.hom v.hom
    (fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a)
  have eg : v = (D.d g).left.appTop ≫ u := CommRingCat.hom_ext (RingHom.ext hg)
  refine ⟨g,(cancel_mono Y.left.toSpecΓ).mp ?_⟩
  rw [Category.assoc,Scheme.toSpecΓ_naturality,← Category.assoc,← hx,← hy,eg,Spec.map_comp]

theorem orbit : OrbitMap D.quotientMap D.d := by
  refine ⟨D.one,D.comp,fun g => ?_,fun a b e => ?_⟩
  · ext1
    exact D.invariant g
  · obtain ⟨g,h⟩ := D.field_fiber a.left b.left (congrArg Over.Hom.left e)
    refine ⟨g,?_⟩
    ext1
    exact h

def deck : Translations D.projection G where
  d g := (D.d g).left
  over := D.invariant
  one := congrArg Over.Hom.left D.one
  mul g h := congrArg Over.Hom.left (D.comp g h)
  transitive x y eq := D.field_fiber x y eq

theorem descend {Z : Scheme} (a : Y.left ⟶ Z)
    (inv : ∀ g, (D.d g).left ≫ a = a) :
    ∃ b : D.quotient.left ⟶ Z, D.projection ≫ b = a := by
  have cover : IsFinite D.projection ∧ Etale D.projection ∧ Surjective D.projection :=
    D.quotient_cover
  obtain ⟨fin,et,sur⟩ := cover
  exact D.deck.descends a inv

end FreeRightAction
end
end ACSP.FreeAction
