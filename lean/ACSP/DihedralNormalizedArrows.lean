import ACSP.DihedralFrameUniqueness

/-! # Pullbacks preserving the frame at the chosen point -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1500000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _)
    {a b c : C} {f g h : X ⟶ X}
open BundleChain

def normalIso (u : z ≫ f = z) (e : Q.pullClass Q f a = b) :=
  (Q.normalize rat u e).choose

def arrow (u : z ≫ f = z) (e : Q.pullClass Q f a = b) :=
  alongSection (Q.normalIso rat u e)

theorem arrow_normal (u : z ≫ f = z) (e : Q.pullClass Q f a = b) :
    Q.Normalized rat u (Q.arrow rat u e) := (Q.normalize rat u e).choose_spec

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

theorem arrow_one (a : C) :
    Q.arrow rat (Category.comp_id z) (Q.pull_id a) = (pushforwardId X).inv.app (Q.rep a) :=
  (Q.normalized_unique rat (Category.id_comp _) (Q.normalIso rat _ _) (Q.arrow_normal rat _ _)
    (Q.normalized_one rat a)).symm

theorem arrow_comp (e : g ≫ f = h) (hh : h ≫ p = p)
    (u : z ≫ f = z) (v : z ≫ g = z) (w : z ≫ h = z)
    (r : Q.pullClass Q f a = b) (s : Q.pullClass Q g b = c) (t : Q.pullClass Q h a = c) :
    chain e (Q.arrow rat u r) (Q.arrow rat v s) = Q.arrow rat w t :=
  Q.normalized_unique rat hh (Q.normalIso rat w t) (Q.arrow_normal rat w t)
    (Q.normalized_comp rat w e (Q.arrow_normal rat u r) (Q.arrow_normal rat v s))

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
