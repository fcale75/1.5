import ACSP.ThetaCohomologyLevel
import ACSP.PullGenerator

/-! # Lifts of translations on global sections -/
namespace ACSP.Inversion.ProjectivePair.Cech.ThetaLinearization
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}
    {k T K : Type} [Field k] [Group T] [Group K]
    {q : Y ⟶ Spec (CommRingCat.of k)} {C : ThetaExtension k T K}
    (B : ThetaLinearization q L C)
set_option maxHeartbeats 1000000

def globalOp (g : T) : Module.End k (Sections q L ⊤) :=
  actOn (B.lift g) (B.over g) (U := ⊤) le_rfl

theorem global_apply (g : T) (z : Sections q L ⊤) :
    B.globalOp g z = (B.lift g).app ⊤ z := by
  change L.presheaf.map (𝟙 _) ((B.lift g).app ⊤ z) = _
  rw [L.presheaf.map_id]
  rfl

theorem global_generates (g : T) (z : Sections q L ⊤) (y : Y) :
    GeneratesNear L y (B.globalOp g z) ↔ GeneratesNear L (B.translate g y) z := by
  let _ := B.iso g
  let _ := B.invertible g
  exact pull_generates_near (B.lift g) (U := ⊤) rfl z y

theorem top_congr {u : Y ⟶ Y} (a : L ⟶ (Scheme.Modules.pushforward t).obj L)
    (b : L ⟶ (Scheme.Modules.pushforward u).obj L)
    (h : t = u) (e : (h ▸ a) = b) (z : Γ(L,⊤)) :
    a.app ⊤ z = (show Γ(L,⊤) from b.app ⊤ z) := by
  subst u
  subst b
  rfl

theorem global_scalar (a : kˣ) (z : Sections q L ⊤) :
    B.globalOp (C.scalar a) z = a.val • z := by
  rw [global_apply]
  exact top_congr _ _ (B.fixed a) (B.central a) z

theorem global_one (z : Sections q L ⊤) : B.globalOp 1 z = z := by
  simpa using B.global_scalar 1 z

theorem global_mul (g h : T) (z : Sections q L ⊤) :
    B.globalOp (g*h) z = B.globalOp g (B.globalOp h z) := by
  rw [global_apply,global_apply,global_apply]
  exact top_congr _ _ (B.comp g h) (B.multiply g h) z

end
end ACSP.Inversion.ProjectivePair.Cech.ThetaLinearization
