import ACSP.DihedralPointRestriction

/-! # Comparing the two exact sequences at the origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain FirstPull
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ Y}
    {d : Y ⟶ X} {f : X ⟶ X} {g : Y ⟶ Y}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem Y B)
    (rx : x ≫ p = 𝟙 _) (ry : y ≫ q = 𝟙 _)
    {a : A} {b : B} (h : y ≫ d = x)
    (i : (pullback d).obj (P.rep a) ≅ Q.rep b)
namespace PointRestriction

def onValue : k ≃ k where
  toFun u := (Q.atPoint ry).symm ((P.fiberMap Q rx ry h i).hom.app ⊤ (P.atPoint rx u))
  invFun v := (P.atPoint rx).symm ((P.fiberMap Q rx ry h i).inv.app ⊤ (Q.atPoint ry v))
  left_inv u := by
    dsimp only
    erw [LinearEquiv.apply_symm_apply]
    have eq := congrArg (fun m => m.app ⊤ (P.atPoint rx u)) (P.fiberMap Q rx ry h i).hom_inv_id
    exact (congrArg (P.atPoint rx).symm eq).trans (LinearEquiv.symm_apply_apply _ _)
  right_inv v := by
    dsimp only
    erw [LinearEquiv.apply_symm_apply]
    have eq := congrArg (fun m => m.app ⊤ (Q.atPoint ry v)) (P.fiberMap Q rx ry h i).inv_hom_id
    exact (congrArg (Q.atPoint ry).symm eq).trans (LinearEquiv.symm_apply_apply _ _)

theorem value_zero : onValue P Q rx ry h i 0 = 0 := by
  change (Q.atPoint ry).symm ((P.fiberMap Q rx ry h i).hom.app ⊤ (P.atPoint rx 0)) = _
  erw [map_zero,map_zero,map_zero]

variable (hd : d ≫ p = q)

theorem boundary_value (u : k) :
    pointed P Q rx ry h i hd (P.atBoundary rx a u) =
      Q.atBoundary ry b (onValue P Q rx ry h i u) := by
  refine (connect P Q rx ry h i hd (P.atPoint rx u)).trans ?_
  exact congrArg (connecting q (PointImage.short (Q.evaluate ry b)))
    ((Q.atPoint ry).apply_symm_apply _).symm

theorem bijective (zero : ∀ v, Q.evalSections ry b v = 0)
    (full : Function.Bijective (induced hd (alongSection i))) :
    Function.Bijective (pointed P Q rx ry h i hd) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have m : w ∈ (P.forgetPoint rx a).ker := by
      rw [LinearMap.mem_ker,← full.1.eq_iff,← forget P Q rx ry h i hd,hw,map_zero,map_zero]
    rw [P.exact_forget] at m
    obtain ⟨u,rfl⟩ := m
    rw [boundary_value] at hw
    have n := LinearMap.mem_ker.mpr hw
    rw [Q.exact_value] at n
    obtain ⟨v,hv⟩ := n
    have hu := (onValue P Q rx ry h i).injective
      (hv.symm.trans ((zero v).trans (value_zero P Q rx ry h i).symm))
    rw [hu,map_zero]
  intro w
  obtain ⟨t,ht⟩ := full.2 (Q.forgetPoint ry b w)
  obtain ⟨v,hv⟩ := P.forget_onto rx a t
  have m : w - pointed P Q rx ry h i hd v ∈ (Q.forgetPoint ry b).ker := by
    rw [LinearMap.mem_ker,map_sub,forget,hv,ht,sub_self]
  rw [Q.exact_forget] at m
  obtain ⟨c,hc⟩ := m
  obtain ⟨u,rfl⟩ := (onValue P Q rx ry h i).surjective c
  exact ⟨P.atBoundary rx a u + v,by rw [map_add,boundary_value,hc,sub_add_cancel]⟩

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
