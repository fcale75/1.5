import ACSP.ProperPointMaps
import ACSP.FiniteKernelPoints
import ACSP.InversionOrigin

/-! # A proper fibre with one rational point is finite and supported there -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech LocalFrameMap
open TwoLines.FiniteKernel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

open MonObj MonoidalCategory CartesianMonoidalCategory
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}

theorem single_point [IsProper X.hom] (b : pt ⟶ X) (h : ∀ x : pt ⟶ X, x = b) :
    Subsingleton X.left ∧ IsFinite X.hom := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  have eq (x : X.left) : x = origin b.left := by
    by_contra bad
    have cl := closed_origin b.left (Over.w b)
    obtain ⟨z,hz,cz⟩ := nonempty_inter_closedPoints
      (show ({origin b.left}ᶜ : Set X.left).Nonempty from ⟨x,bad⟩)
      cl.isOpen_compl.isLocallyClosed
    let u : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cz)
      (pointOfClosedPoint_comp X.hom z cz)
    have e : origin u.left = z := pointOfClosedPoint_apply X.hom z cz _
    rw [h u] at e
    exact hz e.symm
  have sub : Subsingleton X.left := ⟨fun a b => (eq a).trans (eq b).symm⟩
  have : LocallyQuasiFinite X.hom := LocallyQuasiFinite.of_injective
    (fun _ _ _ => sub.elim _ _)
  exact ⟨sub,IsFinite.of_isProper_of_locallyQuasiFinite _⟩

variable [IsProper X.hom] [IsSeparated Y.hom] (f : X ⟶ Y) (b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)


theorem finite_fibre (h : ∀ x : pt ⟶ X, x ≫ f = b ≫ f → x = b) :
    Subsingleton (pullback f (b ≫ f)).left ∧ IsFinite (pullback f (b ≫ f)).hom := by
  have sq := (IsPullback.of_hasPullback f (b ≫ f)).map
    (Over.forget (Spec (CommRingCat.of k)))
  have : IsProper f.left := by
    have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp _ Y.hom
  have : IsProper (pullback.snd f (b ≫ f)).left :=
    MorphismProperty.of_isPullback (P := @IsProper) sq (inferInstanceAs (IsProper f.left))
  have : IsProper (pullback f (b ≫ f)).hom := by
    rw [← Over.w (pullback.snd f (b ≫ f))]
    exact inferInstanceAs (IsProper (_ ≫ 𝟙 (Spec (CommRingCat.of k))))
  let t : pt ⟶ pullback f (b ≫ f) := pullback.lift b (𝟙 _) (Category.id_comp _).symm
  apply single_point t
  intro x
  have q : x ≫ pullback.snd f (b ≫ f) = 𝟙 _ := by
    ext1
    exact (Category.comp_id _).symm.trans (Over.w _)
  apply pullback.hom_ext
  · unfold t
    rw [pullback.lift_fst]
    apply h
    rw [Category.assoc,pullback.condition,← Category.assoc,q,Category.id_comp]
  unfold t
  rw [pullback.lift_snd,q]

end
end ACSP.OriginDivisor
