import ACSP.DeckLocalAction
import ACSP.DeckGlobalFrame

/-! # Removing a common tensor factor from a character on a pullback -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000
variable (T : TensorPairing L P M) (i : (pullback f).obj M ≅ (pullback f).obj L)

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {e : y ≫ f = f}

/-- The canonical deck transformation acts on a trivializing section of f*P by a. -/
def onLine (p : X ⟶ Spec (CommRingCat.of k)) (f : X ⟶ X)
    (P : X.Modules) (e : y ≫ f = f) (a : kˣ) : Prop :=
  ∃ s : Γ(directImage P f,⊤), LocalFrameMap.FrameOn ((pullback f).obj P) (f ⁻¹ᵁ ⊤) s ∧
    (deckAct e P).app ⊤ s = (scalarMap p (directImage P f) a.val).app ⊤ s

include T in
theorem cancel (left : locallyFreeOne L) (right : locallyFreeOne P)
    {a : kˣ} (v : value p f M L e a) : onLine p f P e a := by
  obtain ⟨j,hj⟩ := v
  obtain ⟨s,hs⟩ := glue T j left right
  refine ⟨s,global_frame T j left right hs,?_⟩
  let Q := directImage P f
  let F : TopCat.Sheaf Ab X := ⟨Q.presheaf,Q.isSheaf⟩
  apply F.eq_of_locally_eq' (fun C : Chart L P => C.dom) ⊤
    (fun _ => homOfLE le_top) (cover left right)
  intro C
  let b : C.dom ≤ ⊤ := le_top
  change LocalFrameMap.res Q b ((deckAct e P).app ⊤ s) =
    LocalFrameMap.res Q b ((scalarMap p Q a.val).app ⊤ s)
  rw [← LocalFrameMap.naturality,← LocalFrameMap.naturality]
  exact eigen T j e (p := p) (a := a) hj C.left C.right (hs C)

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
