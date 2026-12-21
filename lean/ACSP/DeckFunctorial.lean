import ACSP.DeckSectionUnique
import ACSP.CechSquareTransition
import ACSP.CechChainScalars

/-! # Pulling a character back along a square of covers -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
variable {X Y : Scheme.{0}} {f g : Y ⟶ X} {t a : X ⟶ X} {v b : Y ⟶ Y}
    {L : X.Modules} {N : Y.Modules}
namespace DeckValue
set_option maxHeartbeats 1200000


theorem chain_top {Z : Scheme.{0}} {u : Z ⟶ Y} {r : Z ⟶ X}
    {P : Z.Modules} (e : u ≫ f = r) (h : L ⟶ (pushforward f).obj N)
    (j : N ⟶ (pushforward u).obj P) (s : Γ(L,⊤)) :
    (chain e h j).app ⊤ s = j.app ⊤ (h.app ⊤ s) :=
  combined_global f e P _

theorem act_top (e : a ≫ t = t) (s : Γ((pullback t).obj L,⊤)) :
    (deckAct e L).app ⊤ s = (bundleTransition L e).app ⊤ s := by
  rw [action_eq]
  exact combined_global t e ((pullback t).obj L) ((bundleTransition L e).app ⊤ s)

theorem section_square (w : g ≫ t = v ≫ f) (i : (pullback f).obj L ≅ N)
    (e : a ≫ t = t) (d : b ≫ v = v) (h : g ≫ a = b ≫ g)
    (s : Γ((pullback t).obj L,⊤)) :
    let j := alongSection (squareIso w i)
    j.app ⊤ ((deckAct e L).app ⊤ s) = (deckAct d N).app ⊤ (j.app ⊤ s) := by
  intro j
  have eq := BundleChain.transition h w w e d i
  erw [act_top e s,act_top (L := N) d (j.app ⊤ s)]
  exact (chain_top h (bundleTransition L e) j s).symm.trans ((congrArg (fun c => Hom.app c ⊤ s) eq).trans
    (chain_top rfl j (bundleTransition N d) s))

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {q : Y ⟶ Spec (CommRingCat.of k)} {c : kˣ}

theorem scalar_top (base : t ≫ p = p) (s : Γ((pullback t).obj L,⊤)) (x : k) :
    (scalarMap p (directImage L t) x).app ⊤ s = (scalarMap p ((pullback t).obj L) x).app ⊤ s := by
  have h : (t.app ⊤ (scalars p ⊤ x) : Γ(X,⊤)) = scalars p ⊤ x := scalar_pull p base ⊤ x
  exact congrArg (fun a : Γ(X,⊤) => a • s) h

theorem onLine.pull (w : g ≫ t = v ≫ f) (i : (pullback f).obj L ≅ N)
    (base : t ≫ p = p) (up : v ≫ q = q) (over : g ≫ p = q)
    {e : a ≫ t = t} (d : b ≫ v = v) (h : g ≫ a = b ≫ g)
    (val : onLine p t L e c) : onLine q v N d c := by
  obtain ⟨s,fr,hs⟩ := val
  let j := alongSection (squareIso w i)
  have fr' : LocalFrameMap.FrameOn ((pullback t).obj L) ⊤ s := fr
  have lifted := alongSection_frame (U := ⊤) (u := s) (squareIso w i) fr'
  refine ⟨j.app ⊤ s,lifted,?_⟩
  have sc := congrArg (fun l : (pullback t).obj L ⟶ (pushforward g).obj ((pullback v).obj N) =>
    l.app ⊤ s) (scalar_over over j c.val)
  have step := section_square w i e d h s
  apply step.symm.trans
  have e₁ := hs.trans (scalar_top (L := L) base s c.val)
  have e₂ := scalar_top (L := N) up (j.app ⊤ s) c.val
  exact (congrArg (fun u : Γ((pullback t).obj L,⊤) => j.app ⊤ u) e₁).trans (sc.trans e₂.symm)

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
