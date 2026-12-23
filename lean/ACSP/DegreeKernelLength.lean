import ACSP.FiniteFlatDegree
import ACSP.CechEulerRank

/-! # The scheme kernel has length equal to the degree

The equalizer with the constant identity map is the fibre over the identity.
Flat base change computes its rank even when the kernel is nonreduced.
-/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
open MonoidalCategory CartesianMonoidalCategory MonObj
open Inversion.ProjectivePair.Cech TwoLines.FiniteKernel
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)

variable [GrpObj Y] (f : X ⟶ Y)
local notation "K" => equalizer f (1 : X ⟶ Y)
local notation "i" => equalizer.ι f (1 : X ⟶ Y)

theorem kernel_square :
    IsPullback (i).left (K).hom f.left (1 : pt ⟶ Y).left := by
  have h : IsPullback i (toUnit K) f (1 : pt ⟶ Y) := by
    refine IsPullback.mk' ?_ (fun _ _ _ e _ => (cancel_mono i).mp e) ?_
    · rw [equalizer.condition,comp_one,comp_one]
    · intro T a b e
      have ha : a ≫ f = a ≫ (1 : X ⟶ Y) := by rw [e,comp_one,comp_one]
      exact ⟨equalizer.lift a ha,equalizer.lift_ι _ _,toUnit_unique _ _⟩
  have h' := h.map (Over.forget S)
  change IsPullback (i).left (toUnit K).left _ _ at h'
  have e : (toUnit K).left = (K).hom :=
    (Category.comp_id _).symm.trans (Over.w (toUnit K))
  rw [e] at h'
  exact h'

theorem degree_length [IsFinite f.left] [Flat f.left] [Surjective f.left]
    [IsLocallyNoetherian Y.left] [PreconnectedSpace Y.left] :
    kernelLength f (degree f.left) := by
  have sq := kernel_square f
  have : IsFinite (K).hom := MorphismProperty.of_isPullback sq inferInstance
  have : Flat (K).hom := MorphismProperty.of_isPullback sq inferInstance
  refine ⟨‹_›,?_⟩
  intro R _ _ _ h
  obtain ⟨e⟩ := h
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let o := IsLocalRing.closedPoint k
  have length := rank_pullback sq o
  rw [← Scheme.Hom.finrank_comp_left_of_isIso e.hom.left (K).hom,Over.w] at length
  have eq : (base k R).hom.finrank o = Module.finrank k R := by
    change (Spec.map (CommRingCat.ofHom (algebraMap k R))).finrank o = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap,Module.rankAtStalk_eq_finrank_of_free]
    rfl
  exact congrArg (Nat.cast : ℕ → ℤ) (length.trans eq)

end
end ACSP.FiniteDegree
