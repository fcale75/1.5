import ACSP.OrbitPointFibers
import ACSP.OrbitMapDescent

/-! # A free action on the affine scheme acts freely on the spectrum of its ring -/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
variable {Y : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 1600000

structure FreeRightAction (G : Type) [Group G] (Y : Over S) where
  d : G → (Y ⟶ Y)
  one : d 1 = 𝟙 Y
  comp : ∀ g h, d (g*h) = d g ≫ d h
  free : ∀ (T : Over S) [Nonempty T.left] (x : T ⟶ Y) (g : G), x ≫ d g = x → g = 1

abbrev functions (Y : Over S) : CommRingCat := Γ(Y.left, ⊤)

namespace FreeRightAction
variable (D : FreeRightAction G Y)
local notation "B" => functions Y

theorem cancel {T : Over S} [Nonempty T.left] (x : T ⟶ Y) (g h : G)
    (e : x ≫ D.d g = x ≫ D.d h) : g = h := by
  apply mul_inv_eq_one.mp
  apply D.free T x
  rw [D.comp,← Category.assoc,e,Category.assoc,← D.comp,mul_inv_cancel,D.one,Category.comp_id]

theorem reverse (g h : G) :
    ((D.d g).left.appTop).hom.comp ((D.d h).left.appTop).hom =
      ((D.d (g*h)).left.appTop).hom := by
  rw [D.comp,Over.comp_left,Scheme.Hom.comp_appTop]
  rfl

def onRing : G →* (B ≃+* B) where
  toFun g := RingEquiv.ofRingHom ((D.d g).left.appTop).hom ((D.d g⁻¹).left.appTop).hom
    (by rw [D.reverse,mul_inv_cancel,D.one,Over.id_left,Scheme.Hom.id_appTop]; rfl)
    (by rw [D.reverse,inv_mul_cancel,D.one,Over.id_left,Scheme.Hom.id_appTop]; rfl)
  map_one' := by
    ext x
    change (D.d 1).left.appTop.hom x = x
    rw [D.one,Over.id_left,Scheme.Hom.id_appTop]
    rfl
  map_mul' g h := by
    ext x
    exact DFunLike.congr_fun (D.reverse g h).symm x

theorem onRing_eval (g : G) (x : B) : D.onRing g x = (D.d g).left.appTop.hom x := rfl

theorem ring_free [IsAffine Y.left] : FreeAction.free D.onRing := by
  intro K _ v g h e
  let u := Spec.map (CommRingCat.ofHom v) ≫ Y.left.isoSpec.inv
  let T := Over.mk (u ≫ Y.hom)
  let x : T ⟶ Y := Over.homMk u rfl
  have : Nonempty T.left := ⟨IsLocalRing.closedPoint K⟩
  apply D.cancel x g h
  ext1
  change u ≫ (D.d g).left = u ≫ (D.d h).left
  apply (cancel_mono Y.left.toSpecΓ).mp
  have base : u ≫ Y.left.toSpecΓ = Spec.map (CommRingCat.ofHom v) := by
    change (_ ≫ Y.left.isoSpec.inv) ≫ Y.left.isoSpec.hom = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [Category.assoc,Scheme.toSpecΓ_naturality,← Category.assoc,base,← Spec.map_comp,
    Category.assoc,Scheme.toSpecΓ_naturality,← Category.assoc,base,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e))

end FreeRightAction
end
end ACSP.FreeAction
