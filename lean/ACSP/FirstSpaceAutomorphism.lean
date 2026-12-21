import ACSP.FirstSpaceCommutation
import ACSP.ThetaProjectiveCommutation

/-! # An isomorphism of the bundle over a scheme automorphism acts invertibly -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct Module
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {D : FirstSpace k}
set_option maxHeartbeats 1800000

theorem undo_left {C : Type*} [Category C] {X Y Z T : C}
    (f : X ⟶ Y) [IsIso f] (u : X ⟶ Z) (a : T ≅ Z) :
    f ≫ (inv f ≫ u ≫ a.inv) ≫ a.hom = u := by simp

theorem undo_right {C : Type*} [Category C] {X Y Z T : C}
    (u : X ⟶ Z) (a : T ≅ Z) (g : Y ≅ T) :
    (u ≫ a.inv ≫ g.inv) ≫ g.hom ≫ a.hom = u := by simp

theorem Map.pull_bijective (r : Map D D) [IsIso r.f] [IsIso r.lift] :
    Function.Bijective r.pull := by
  let u := Map.vertical (C := D) (𝟙 D.L)
  have id (x : D.H1) : u.pull x = x :=
    (Map.pull_vertical _ _).trans (firstMap_identity D.p D.D _ x)
  have over : inv r.f ≫ D.p = D.p := by rw [← cancel_epi r.f,IsIso.hom_inv_id_assoc,r.over]
  have : (pushforward r.f).IsEquivalence := translation_equivalence r.f
  let a := combineImages r.f (IsIso.inv_hom_id r.f)
  let b := combineImages (inv r.f) (IsIso.hom_inv_id r.f)
  let s : Map D D := ⟨inv r.f,over,(pushforward r.f).preimage
    (inv r.lift ≫ u.lift ≫ a.inv.app D.L)⟩
  let t : Map D D := ⟨inv r.f,over,u.lift ≫ b.inv.app D.L ≫ (pushforward (inv r.f)).map (inv r.lift)⟩
  have left : Map.composite r s u := by
    refine ⟨IsIso.inv_hom_id r.f,?_⟩
    change r.lift ≫ (pushforward r.f).map ((pushforward r.f).preimage _) ≫ a.hom.app D.L = _
    rw [Functor.map_preimage]
    exact undo_left r.lift u.lift (a.app D.L)
  have right : Map.composite t r u := by
    refine ⟨IsIso.hom_inv_id r.f,?_⟩
    change (u.lift ≫ b.inv.app D.L ≫ (pushforward (inv r.f)).map (inv r.lift)) ≫
      (pushforward (inv r.f)).map r.lift ≫ b.hom.app D.L = _
    exact undo_right u.lift (b.app D.L) ((pushforward (inv r.f)).mapIso (asIso r.lift))
  exact ⟨Function.LeftInverse.injective (g := s.pull)
    (fun x => (Map.pull_composite left x).trans (id x)),
    fun x => ⟨t.pull x,(Map.pull_composite right x).trans (id x)⟩⟩

namespace BaseChange.Operator
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]

theorem act_unit (r : U.Operator) [IsIso r.m.f] [IsIso r.m.lift] : IsUnit r.act := by
  have bij : Function.Bijective r.act :=
    U.identify.symm.bijective.comp (r.m.pull_bijective.comp U.identify.bijective)
  let e := LinearEquiv.ofBijective r.act bij
  refine ⟨⟨r.act,e.symm.toLinearMap,?_,?_⟩,rfl⟩
  · exact LinearMap.ext (fun x => e.apply_symm_apply x)
  exact LinearMap.ext (fun x => e.symm_apply_apply x)

end BaseChange.Operator
end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
