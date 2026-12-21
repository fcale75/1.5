import ACSP.EffectiveCurveTwist

/-! # Every class becomes effective after adding sufficiently many copies of the origin -/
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

variable {a : A} (H : curveCharts c P.rep a)

theorem twist (aff : IsAffineOpen H.A) (b : A) :
    ∃ n : ℕ, effective c P (b + n • a) := by
  let x : Points k := .some 0 0 (finite_zero k)
  have hx : origin (points c x) ∈ H.A := H.on _ _ _
  obtain ⟨s,hs⟩ := LineExtension.generate (P.line b) aff _ hx
  obtain ⟨V,j,⟨av,_⟩,mem⟩ := affine_frame (P.line b) H.B _ H.near
  let f := param c P H j
  have ov : C.left.basicOpen f = H.A ⊓ V := overlap c P H j
  have ne : ((C.left.basicOpen f) : Set C.left).Nonempty := by
    rw [ov]
    exact nonempty_preirreducible_inter H.A.isOpen V.isOpen ⟨_,hx⟩ ⟨_,mem⟩
  let i : C.left.basicOpen f ≤ H.A := ov.le.trans inf_le_left
  obtain ⟨n,t,ht⟩ := LineExtension.extend (P.line b) av.isCompact f ne
    (LocalFrameMap.res (P.rep b) i s)
  refine ⟨n,clear c P H j mem n b s t ?_ hx (((frames c P b).ev_ne x hx s).mpr hs)⟩
  have eq := congrArg (LocalFrameMap.res (P.rep b) ov.ge) ht
  unfold LocalFrameMap.res LineExtension.multiple at eq
  rw [(P.rep b).map_smul,map_pow,SectionProduct.restrict_twice,
    SectionProduct.restrict_twice,← Functor.map_comp_apply] at eq
  exact eq

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
