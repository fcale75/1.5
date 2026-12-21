import ACSP.EffectiveCurveOverlap

/-! # Absorb a power of the parameter into a twist by the origin -/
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
    (mem : origin (points c 0) ∈ V)

include mem in
theorem glue {b : A} (s : Γ(P.rep b,H.A)) (t : Γ(P.rep b,V))
    (eq : LocalFrameMap.res (P.rep b) (inf_le_left : H.A ⊓ V ≤ H.A) s =
      LocalFrameMap.res (P.rep b) inf_le_right t)
    {x : Points k} (hx : origin (points c x) ∈ H.A)
    (nz : (frames c P b).ev x hx s ≠ 0) : effective c P b := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  let D := frames c P b
  let f := fun z => if h : origin (points c z) ∈ H.A then D.ev z h s else D.ev 0 mem t
  have onA (z : Points k) (h : origin (points c z) ∈ H.A) : f z = D.ev z h s :=
    dite_eq_left h
  have onV (z : Points k) (h : origin (points c z) ∈ V) : f z = D.ev z h t := by
    cases z with
    | zero => exact dite_eq_right H.off
    | some u v g =>
      have hz : origin (points c (.some u v g)) ∈ H.A ⊓ V := ⟨H.on u v g,h⟩
      rw [onA _ (H.on u v g),← D.ev_restrict _ inf_le_left hz s,eq,D.ev_restrict]
  have rep : D.Represented f := by
    intro z
    cases z with
    | zero => exact ⟨V,mem,t,fun y hy => (onV y hy).symm⟩
    | some u v h => exact ⟨H.A,H.on u v h,s,fun y hy => (onA y hy).symm⟩
  obtain ⟨r,hr⟩ := D.glue f rep
  exact ⟨r,x,fun e => nz ((onA x hx).symm.trans ((hr x).symm.trans e))⟩

include mem in
theorem clear (n : ℕ) (b : A) (s : Γ(P.rep b,H.A)) (t : Γ(P.rep b,V))
    (eq : LocalFrameMap.res (P.rep b) (inf_le_right : H.A ⊓ V ≤ V) t =
      (C.left.presheaf.map (homOfLE (inf_le_right : H.A ⊓ V ≤ V)).op (param c P H j))^n •
        LocalFrameMap.res (P.rep b) inf_le_left s)
    {x : Points k} (hx : origin (points c x) ∈ H.A)
    (nz : (frames c P b).ev x hx s ≠ 0) : effective c P (b + n • a) := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero,one_smul] at eq
    rw [zero_smul,add_zero]
    exact glue c P H mem s t eq.symm hx nz
  | succ n ih =>
    let T := P.product b a
    let e := LocalFrameMap.res (P.rep a) j H.e
    rw [succ_nsmul',← add_assoc]
    refine ih (b+a) (T.mul H.A s H.a) (T.mul V t e) ?_ ?_
    · rw [← T.natural,← T.natural,eq,transition c P H j inf_le_left inf_le_right,
        map_smul,LinearMap.smul_apply,map_smul,pow_succ,mul_smul]
    · have ha := ((frames c P a).ev_ne x hx H.a).mpr ⟨_,le_rfl,hx,H.frameA⟩
      have h := (frames c P (b+a)).ev_tensor (frames c P b) (frames c P a) T x hx s H.a
      exact fun e₀ => mul_ne_zero (mul_ne_zero nz ha) (Units.ne_zero _) (h.symm.trans e₀)

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
