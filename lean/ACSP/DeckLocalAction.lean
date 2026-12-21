import ACSP.DeckLocalSection

/-! # Cancelling a tensor factor preserves the character of translations -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000
variable (T : TensorPairing L P M) (i : (pullback f).obj M ≅ (pullback f).obj L)

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (e : y ≫ f = f)

theorem action_eq (L : X.Modules) :
    deckAct e L = (pushforward f).map (bundleTransition L e) ≫
      (combineImages f e).hom.app ((pullback f).obj L) := by
  have h : deckLift e L = bundleTransition L e := by
    apply overComp_injective L e
    exact (deck_fixed e L).trans (transition_unit L e).symm
  rw [deckAct,h]
  rfl

theorem image_action {a : kˣ} (hi : alongSection i = scalarMap p M a.val ≫
    overComp e (alongSection i) (bundleTransition L e)) (l : Γ(L,U)) (d : Γ(P,U)) :
    image T i l d = scalars p U a.val • (deckAct e L).app U (image T i l d) := by
  have h : alongSection i = scalarMap p M a.val ≫ alongSection i ≫ deckAct e L := by
    rw [action_eq,← overComp]
    exact hi
  have q := congrArg (fun g : M ⟶ directImage L f => g.app U (T.mul U l d)) h
  apply q.trans
  exact (alongSection i ≫ deckAct e L).app_smul (scalars p U a.val) (T.mul U l d)

theorem eigen {a : kˣ} (hi : alongSection i = scalarMap p M a.val ≫
    overComp e (alongSection i) (bundleTransition L e))
    {l : Γ(L,U)} {d : Γ(P,U)} {s : Γ((pullback f).obj P,f ⁻¹ᵁ U)}
    (hl : LocalFrameMap.FrameOn L U l) (hd : LocalFrameMap.FrameOn P U d)
    (v : represents T i l d s) :
    (deckAct e P).app U s = (scalarMap p (directImage P f) a.val).app U s := by
  obtain ⟨c,hc,rfl⟩ := v
  let r := f.app U (scalars p U a.val)
  have eq : image T i l d = r •
      (show Γ((pullback f).obj L,f ⁻¹ᵁ U) from (deckAct e L).app U (image T i l d)) :=
    image_action T i e (p := p) (a := a) hi l d
  have fix : (deckAct e L).app U (LocalFrameMap.pullSection f L U l) =
      LocalFrameMap.pullSection f L U l :=
    congrArg (fun g : L ⟶ directImage L f => g.app U l) (deck_fixed e L)
  rw [← hc,deck_smul] at fix
  have char : deckRing e U c = r*c := by
    apply (basis T i hl hd).1
    change deckRing e U c • image T i l d = (r*c) • image T i l d
    calc
      _ = r • (c • image T i l d) := by
        rw [← fix,smul_comm r,← eq]
      _ = _ := (mul_smul _ _ _).symm
  rw [deck_on_frame,char,mul_smul]
  rfl

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
