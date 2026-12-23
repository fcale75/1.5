import ACSP.AmpleBySections
import ACSP.CubicIdentityDivisor

/-! # The nonvanishing locus of the section at infinity -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve Polarization
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C] [IsProper C.hom]
    [AlgebraicGeometry.IsIntegral C.left] {A : Type} [AddCommGroup A]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C)}
    {R : PicardSystem C.left A} (O : OriginClass c R) (T : PicardProducts C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem open_eq {Y : Scheme.{0}} [JacobsonSpace Y] {U V : Set Y}
    (u : IsOpen U) (v : IsOpen V)
    (e : ∀ z : Y, IsClosed ({z} : Set Y) → (z ∈ U ↔ z ∈ V)) : U = V := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra bad
    obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints
      (show (U ∩ Vᶜ).Nonempty from ⟨x,hx,bad⟩) (u.isLocallyClosed.inter v.isClosed_compl.isLocallyClosed)
    exact hz.2 ((e z cl).mp hz.1)
  intro x hx
  by_contra bad
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints
    (show (V ∩ Uᶜ).Nonempty from ⟨x,hx,bad⟩) (v.isLocallyClosed.inter u.isClosed_compl.isLocallyClosed)
  exact hz.2 ((e z cl).mpr hz.1)

attribute [local instance] PicardProducts.c PicardProducts.a

include T in
theorem affine_locus (H : CubicAffine C.hom (fun x => (c (.ofAdd x)).left))
    (charts : curveCharts c R.rep O.base) : cuts R O.base H.A := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) c
  obtain ⟨⟨B⟩,_⟩ := curve_frames c R.rep O.base reps
  let r := fun x : Points k => (c (.ofAdd x)).left
  have b : PointFrames C.hom r (R.rep ((1:ℕ) • O.base)) := B 1
  rw [one_smul] at b
  obtain ⟨s,hs⟩ := charts.exists_section b
  have zero := charts.zero_locus b hs
  refine ⟨s,open_eq (PointFrames.generators_open s) H.A.isOpen ?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := b.cover z hz
  change GeneratesNear _ (origin (r x)) s ↔ _
  rw [← b.ev_ne x (U := ⊤) trivial s]
  cases x with
  | zero => exact iff_of_false (not_not.mpr zero.1) H.off
  | some x y h => exact iff_of_true (zero.2 _ (by intro e; cases e)) (H.on x y h)

end
end ACSP.OriginDivisor
