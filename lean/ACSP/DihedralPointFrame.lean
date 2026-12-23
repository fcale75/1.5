import ACSP.DihedralGeometricMaps
import ACSP.PointImageCommon

/-! # A common target for evaluation at a rational point

The constant self-map pulls every line bundle back to the zero class.
Restricting that isomorphism at the point identifies all the fibres.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1500000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _)
    {a b c : C} {f g h : X ⟶ X}

abbrev fiberZero (z : Spec (CommRingCat.of k) ⟶ X) :=
  (pullback z).obj (Q.rep 0)

def fiberFrame (rat : z ≫ p = 𝟙 _) (a : C) :
    (pullback z).obj (Q.rep a) ≅ Q.fiberZero z := by
  have h : Q.pullClass Q (p ≫ z) a = 0 :=
    Q.pull_constant Q _ (z (IsLocalRing.closedPoint k))
      (fun y => congrArg (fun t => z t) (Subsingleton.elim (p y) _)) a
  let i := ((Q.pull_iff Q _ _ _).mp h).some
  have e : z ≫ (p ≫ z) = z := by rw [← Category.assoc,rat,Category.id_comp]
  exact (compositePull (Q.rep a) e).symm ≪≫ (pullback z).mapIso i

def evaluate (rat : z ≫ p = 𝟙 _) (a : C) : Q.rep a ⟶ (pushforward z).obj (Q.fiberZero z) :=
  alongSection (Q.fiberFrame rat a)

instance evaluate_epi (a : C) : Epi (Q.evaluate rat a) :=
  PointImage.along_epi rat (Q.line a) (Q.fiberFrame rat a)

def atPoint (rat : z ≫ p = 𝟙 _) :
    k ≃ₗ[k] Sections p ((pushforward z).obj (Q.fiberZero z)) ⊤ :=
  PointImage.trivialization rat (Q.line 0)

theorem fiber_free (z : Spec (CommRingCat.of k) ⟶ X) : locallyFreeOne (Q.fiberZero z) := by
  intro x
  obtain ⟨U,h,e,t⟩ := Q.line 0 (z x)
  exact ⟨z ⁻¹ᵁ U,h,_,inverseImage_frame z t⟩

def Normalized (rat : z ≫ p = 𝟙 _) (u : z ≫ f = z)
    (l : Q.rep a ⟶ (pushforward f).obj (Q.rep b)) : Prop :=
  l ≫ (pushforward f).map (Q.evaluate rat b) =
    Q.evaluate rat a ≫ PointImage.act u (Q.fiberZero z)

theorem normalize (u : z ≫ f = z) (e : Q.pullClass Q f a = b) :
    ∃ i : (pullback f).obj (Q.rep a) ≅ Q.rep b, Q.Normalized rat u (alongSection i) := by
  obtain ⟨i⟩ := (Q.pull_iff Q _ _ _).mp e
  obtain ⟨s,hs⟩ := PointImage.normalize rat (Q.fiber_free z) (Q.atPoint rat) u i
    (Q.fiberFrame rat a) (Q.fiberFrame rat b)
  exact ⟨PointImage.rescale p i s,hs⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
