import ACSP.UniversalShiftMatrix
import ACSP.FirstSpaceCommutator

/-! # The intrinsic commutator on the scheme-theoretic kernel -/
namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : LocalFrameMap.locallyFreeOne C.L)
local notation "R₂" => D.R ⊗[k] D.R
local notation "orig" => productMap D.origin D.origin
local notation "van" => C.scalarAcyclic line D.R
local notation "van₂" => C.scalarAcyclic line (R₂)
local notation "pt" => Subtype.val (universal D)
set_option maxHeartbeats 4000000


variable [IsCommMonObj C.overSpace]
local notation "P" => C.fromScalars orig van₂

def Ratio (t : Lift C D line) (u : (R₂)ˣ) : Prop :=
  (first C D line t).HasRatio P (second C D line t) (commute C D line t) u

variable [CharP k 2] [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]

theorem unique (t : Lift C D line) : ∃! u : (R₂)ˣ, Ratio C D line t u := by
  let j := LinearEquiv.refl k C.H1
  have bij := (C.scalarProduct orig j line van₂
    (show (η[C.overSpace]).left ≫ C.p = 𝟙 _ from Over.w _)).bijective
  have : IsIso (first C D line t).lift := onSquare_iso C D line t includeLeft
  have : IsIso (second C D line t).lift := onSquare_iso C D line t includeRight
  exact Map.unique_ratio P _ _ (C.line_after_change line _) bij (commute C D line t)

theorem independent (t w : Lift C D line) {u : (R₂)ˣ} (h : Ratio C D line t u) :
    Ratio C D line w u := by
  let j := LinearEquiv.refl k C.H1
  have bij := (C.scalarProduct orig j line van₂
    (show (η[C.overSpace]).left ≫ C.p = 𝟙 _ from Over.w _)).bijective
  have iso (x : Lift C D line) (i : D.R →ₐ[k] R₂) : IsIso (onSquare C D line x i).lift :=
    onSquare_iso C D line x i
  have scale (i : D.R →ₐ[k] R₂) :
      ∃ a : (R₂)ˣ, onSquare C D line w i = (onSquare C D line t i).rescale P a :=
    Map.is_rescale P _ _ (C.line_after_change line _) bij rfl
  obtain ⟨a,ha⟩ := scale includeLeft
  obtain ⟨b,hb⟩ := scale includeRight
  have over (i : D.R →ₐ[k] R₂) : (onSquare C D line t i).overRing P P (AlgHom.id k _) :=
    C.shiftMap_over orig van₂ _ _
  have eq := Map.rescale_ratio P _ _ (over includeLeft) (over includeRight) a b
    (e := commute C D line t) (u := u) h
  exact (show ∀ (r s : (C.overAlgebra orig van₂).Map (C.overAlgebra orig van₂))
      (er : r = (first C D line t).rescale P a)
      (es : s = (second C D line t).rescale P b)
      (e : r.f ≫ s.f = s.f ≫ r.f), r.HasRatio P s e u from by
      rintro r s rfl' rfl'' e
      subst r s
      exact eq) _ _ ha hb (commute C D line w)

end
end ACSP.Inversion.UniversalShift
