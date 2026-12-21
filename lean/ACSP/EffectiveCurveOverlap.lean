import ACSP.EffectiveCurveSection
import ACSP.CubicCharts

/-! # The parameter t cuts out the complement of the affine chart near infinity -/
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

variable {a : A} (H : curveCharts c P.rep a) {V : C.left.Opens} (j : V ≤ H.B)

abbrev param := C.left.presheaf.map (homOfLE (j.trans H.inside)).op H.t

omit [AlgebraicGeometry.IsIntegral C.left] in
theorem overlap :
    C.left.basicOpen (param c P H j) = H.A ⊓ V := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  let K : CubicCharts C.hom (points c) :=
    ⟨H.A,H.off,H.on,H.xCoord,H.yCoord,H.affine,H.W,H.aff,H.mem,H.t,H.w,H.gen,
      H.cubic,H.zeroT,H.zeroW,H.change⟩
  have cov := (frames c P a).cover
  unfold param
  rw [Scheme.basicOpen_res]
  apply le_antisymm
  · refine le_inf ?_ inf_le_left
    intro z hz
    by_contra bad
    let U := V ⊓ C.left.basicOpen H.t
    have ne : ((U : Set C.left) ∩ (H.A : Set C.left)ᶜ).Nonempty := ⟨z,hz,bad⟩
    obtain ⟨u,hu,cl⟩ := nonempty_inter_closedPoints ne
      (U.isOpen.isLocallyClosed.inter H.A.isOpen.isClosed_compl.isLocallyClosed)
    obtain ⟨x,rfl⟩ := cov u cl
    cases x with
    | zero => exact (RationalValue.basic _ H.mem H.t).mpr H.zeroT hu.1.2
    | some x y h => exact hu.2 (H.on x y h)
  · exact le_inf inf_le_right ((le_inf inf_le_left (inf_le_right.trans
      (j.trans H.small))).trans (K.overlap cov))

omit [AlgebraicGeometry.IsIntegral C.left] [IsProper C.hom] [IsAlgClosed k] in
theorem transition {U : C.left.Opens} (i : U ≤ H.A) (l : U ≤ V) :
    LocalFrameMap.res (P.rep a) i H.a =
      C.left.presheaf.map (homOfLE l).op (param c P H j) •
        LocalFrameMap.res (P.rep a) l (LocalFrameMap.res (P.rep a) j H.e) := by
  have h := congrArg (LocalFrameMap.res (P.rep a) (le_inf i (l.trans j))) H.transition
  unfold param LocalFrameMap.res at *
  rw [(P.rep a).map_smul,SectionProduct.restrict_twice,SectionProduct.restrict_twice,
    ← Functor.map_comp_apply] at h
  rw [SectionProduct.restrict_twice,← Functor.map_comp_apply]
  exact h

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
