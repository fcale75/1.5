import ACSP.DeckCancelTensor

/-! # Reading the character on any nonzero section -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X} (rat : z ≫ p = 𝟙 _)
    (over : f ≫ p = p) {e : y ≫ f = f} {a b : kˣ}

theorem nonzero (s : Sections p (directImage P f) ⊤)
    (fr : LocalFrameMap.FrameOn ((pullback f).obj P) (f ⁻¹ᵁ ⊤) s)
    (point : Spec (CommRingCat.of k) ⟶ X) (h : point ≫ p = 𝟙 _) : s ≠ 0 := by
  intro hs
  have he : (0 : Γ(X,f ⁻¹ᵁ ⊤)) = 1 := by
    apply (gen fr).1
    change (0 : Γ(X,f ⁻¹ᵁ ⊤)) • (show Γ((pullback f).obj P,f ⁻¹ᵁ ⊤) from s) =
      (1 : Γ(X,f ⁻¹ᵁ ⊤)) • (show Γ((pullback f).obj P,f ⁻¹ᵁ ⊤) from s)
    rw [zero_smul,one_smul]
    exact hs.symm
  apply zero_ne_one (α := k)
  have hz : point (IsLocalRing.closedPoint k) ∈ f ⁻¹ᵁ (⊤ : X.Opens) := trivial
  apply (PointImage.scalar_bijective h hz).1
  exact congrArg (point.app _) (by rw [map_zero,map_one,he])

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
include rat over in
theorem span (s : Sections p (directImage P f) ⊤)
    (fr : LocalFrameMap.FrameOn ((pullback f).obj P) (f ⁻¹ᵁ ⊤) s)
    (t : Sections p (directImage P f) ⊤) : ∃ c : k, t = c • s := by
  obtain ⟨r,hr⟩ := (gen fr).2 t
  obtain ⟨c,hc⟩ := global_constant rat r
  have h : r = f.app ⊤ (scalars p ⊤ c) := by
    rw [scalar_pull p over]
    have he := hc ⊤
    change X.presheaf.map (𝟙 (.op ⊤)) r = _ at he
    rw [X.presheaf.map_id] at he
    exact he
  refine ⟨c,?_⟩
  rw [h] at hr
  exact hr.symm

include rat over in
theorem onLine.action (u : onLine p f P e a) (t : Sections p (directImage P f) ⊤) :
    onSections p (deckAct e P) ⊤ t = a.val • t := by
  obtain ⟨s,fr,hs⟩ := u
  obtain ⟨c,rfl⟩ := span rat over s fr t
  have eq : onSections p (deckAct e P) ⊤ s = a.val • (show Sections p (directImage P f) ⊤ from s) := hs
  rw [_root_.map_smul,eq,smul_comm]

include rat over in
theorem onLine.unique (u : onLine p f P e a) (v : onLine p f P e b) : a = b := by
  obtain ⟨s,fr,hs⟩ := v
  have eq : onSections p (deckAct e P) ⊤ s = b.val • (show Sections p (directImage P f) ⊤ from s) := hs
  exact Units.ext (smul_left_injective k (nonzero (p := p) (f := f) (P := P) s fr z rat)
    ((u.action rat over s).symm.trans eq))

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
