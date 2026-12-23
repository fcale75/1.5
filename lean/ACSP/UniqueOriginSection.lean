import ACSP.OriginAffineLocus

/-! # The canonical section spans and its zero scheme is the origin -/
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

def onlySection {Y : Scheme.{0}} (L : Y.Modules)
    (o : Spec (CommRingCat.of k) ⟶ Y) : Prop :=
  ∃ s : Γ(L,⊤), SectionDivisor.CutsOut (L := L) s o ∧
    ∀ t : Γ(L,⊤), ∃ a : Γ(Y,⊤), t = a • s

attribute [local instance] PicardProducts.c PicardProducts.a

include T in
theorem unique_section (charts : curveCharts c R.rep O.base) :
    onlySection (R.rep O.base) (identityPoint C) := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) c
  obtain ⟨⟨A⟩,⟨B⟩⟩ := curve_frames c R.rep O.base reps
  let E := fun n : ℕ => R.rep (n • O.base)
  let r := fun x : Points k => (c (.ofAdd x)).left
  have H : OriginChart C.hom r (E 1) := by
    unfold E
    rw [one_smul]
    exact charts
  obtain ⟨u,hu⟩ := H.exists_section (A 1)
  let D : SectionPowers C.hom r E := ⟨A,B,u,H.zero_locus (A 1) hu⟩
  have simple := H.simple_zero (A 1) hu
  obtain ⟨s,t,hx,hy⟩ := H.coordinate_sections D hu
  have cut := (A 1).cuts_out D.zero simple
  have eq : r 0 = identityPoint C := by unfold r; rw [ofAdd_zero,map_one]; rfl
  suffices onlySection (E 1) (r 0) by
    unfold E at this
    rwa [one_smul,eq] at this
  refine ⟨u,cut,?_⟩
  intro v
  obtain ⟨a,e⟩ := D.span_from_xy simple s t hx hy v
  exact ⟨scalars C.hom ⊤ a,e⟩

end
end ACSP.OriginDivisor
