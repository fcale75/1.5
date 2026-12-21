import ACSP.EffectiveCurveSeparation
import ACSP.EffectiveCurveSubtract
import ACSP.EffectiveCurveExtension
import ACSP.CubicPicardClass

/-! # The Picard group of the elliptic curve from its affine Weierstrass chart -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {A : Type} [AddCommGroup A] (P : PicardSystem C.left A)
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace Divisor

attribute [local instance] PicardProducts.c PicardProducts.a
variable (S : PicardProducts C) {a : A}

def ofCharts (H : curveCharts c P.rep a) (aff : IsAffineOpen H.A) :
    OriginClass c P where
  base := a
  separates := separates c P S H
  generates := by
    let δ := P.difference S.double S.triple (S.universal.faces P S.double S.triple) c a
    have eq (x : Points k) : a + δ x = tr c P x a := by
      change a + (tr c P x a - a) = _
      abel
    exact divisor_sum a δ (effective c P)
      (fun x => by rw [eq]; exact no_inverse c P H x)
      (fun hb hd => add c P hb hd)
      (fun hb ne => by
        obtain ⟨x,hx⟩ := subtract c P H hb ne
        exact ⟨x,by rw [eq]; exact hx⟩)
      (twist c P H aff)

omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem open_le {U V : C.left.Opens}
    (h : ∀ x, origin (points c x) ∈ U → origin (points c x) ∈ V) : U ≤ V := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  intro z hz
  by_contra bad
  have ne : ((U : Set C.left) ∩ (V : Set C.left)ᶜ).Nonempty := ⟨z,hz,bad⟩
  obtain ⟨u,hu,cl⟩ := nonempty_inter_closedPoints ne
    (U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨x,rfl⟩ := group_closed_points c u cl
  exact hu.2 (h x hu.1)

include S in
theorem of_affine (F : CubicAffine C.hom (points c)) :
    ∃ O : OriginClass c P, Nonempty (curveCharts c P.rep O.base) := by
  obtain ⟨a,⟨H⟩⟩ := origin_class c P.rep P.onto F
  have eq : H.A = F.A := by
    apply le_antisymm
    · apply open_le c
      intro q hx
      cases q with
      | zero => exact (H.off hx).elim
      | some x y h => exact F.on x y h
    · apply open_le c
      intro q hx
      cases q with
      | zero => exact (F.off hx).elim
      | some x y h => exact H.on x y h
  exact ⟨ofCharts c P S H (eq.symm ▸ F.aff),⟨H⟩⟩

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
