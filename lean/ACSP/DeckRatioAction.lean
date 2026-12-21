import ACSP.DeckFunctorial

/-! # The scalar on the quotient of two trivialized pullbacks -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L M P : X.Modules}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {e : y ≫ f = f} {a b : kˣ}
namespace DeckValue
set_option maxHeartbeats 1200000


theorem exchange (over : f ≫ p = p) (i : (pullback f).obj M ≅ (pullback f).obj L)
    (hi : alongSection i = scalarMap p M b.val ≫
      overComp e (alongSection i) (bundleTransition L e)) :
    bundleTransition M e ≫ (pushforward y).map i.hom =
      scalarMap p ((pullback f).obj M) b.val ≫ i.hom ≫ bundleTransition L e := by
  apply overComp_injective M e
  change chain e (LocalFrameMap.pull f M) (bundleTransition M e ≫ (pushforward y).map i.hom) =
    overComp e (LocalFrameMap.pull f M) (scalarMap p _ b.val ≫ i.hom ≫ bundleTransition L e)
  rw [post_chain,unit_step,scale over]
  have eq : LocalFrameMap.pull f M ≫ (pushforward f).map i.hom = alongSection i :=
    ((pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm
  have h := mid_chain e i.hom (LocalFrameMap.pull f M) (bundleTransition L e)
  rw [eq] at h
  rw [eq,hi]
  exact congrArg (fun z => scalarMap p M b.val ≫ z) h

theorem ratio_action (over : f ≫ p = p) (i : (pullback f).obj M ≅ (pullback f).obj L)
    (hi : alongSection i = scalarMap p M b.val ≫
      overComp e (alongSection i) (bundleTransition L e))
    (s : Γ((pullback f).obj M,⊤)) :
    i.hom.app ⊤ ((deckAct e M).app ⊤ s) =
      (deckAct e L).app ⊤ (i.hom.app ⊤ ((scalarMap p ((pullback f).obj M) b.val).app ⊤ s)) := by
  erw [act_top e s,act_top (L := L) e]
  exact congrArg (fun j : (pullback f).obj M ⟶ (pushforward y).obj ((pullback f).obj L) =>
    j.app ⊤ s) (exchange (b := b) over i hi)

theorem multiply (over : f ≫ p = p) (v : value p f M L e b)
    (u : onLine p f L e a) : onLine p f M e (a*b) := by
  obtain ⟨i,hi⟩ := v
  obtain ⟨s,fr,hs⟩ := u
  let t : Γ((pullback f).obj M,⊤) := i.inv.app ⊤ s
  have eq : i.hom.app ⊤ t = s := by
    exact congrArg (fun j : (pullback f).obj L ⟶ (pullback f).obj L => j.app ⊤ s) i.inv_hom_id
  refine ⟨t,frame_iso i.symm fr,?_⟩
  let j := (pushforward f).map i.hom
  apply (ConcreteCategory.bijective_of_isIso (j.app ⊤)).1
  have r := ratio_action (b := b) over i hi t
  have q : j.app ⊤ t = s := eq
  have rel : j.app ⊤ ((deckAct e M).app ⊤ t) =
      (deckAct e L).app ⊤ (j.app ⊤ ((scalarMap p (directImage M f) b.val).app ⊤ t)) := by
    erw [scalar_top (L := M) over t]
    exact r
  change j.app ⊤ ((deckAct e M).app ⊤ t) =
    j.app ⊤ (scalars p ⊤ (a*b).val • (show Γ(directImage M f,⊤) from t))
  rw [rel]
  change (deckAct e L).app ⊤ (j.app ⊤ (scalars p ⊤ b.val •
    (show Γ(directImage M f,⊤) from t))) = _
  rw [Hom.app_smul,Hom.app_smul,Hom.app_smul,q,hs]
  change scalars p ⊤ b.val • scalars p ⊤ a.val • s = scalars p ⊤ (a.val*b.val) • s
  rw [← mul_smul,map_mul,mul_comm]

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
