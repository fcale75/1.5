import ACSP.CurveChartBasis

/-! # Effect of inversion on the parameter and on the local frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve
namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginChart p c L)


open WeierstrassCurve

theorem neg_parameter (z : Points k) (hz : origin (c z) ∈ H.B)
    (hn : origin (c (-z)) ∈ H.B) :
    value (c (-z)) (H.inside hn) H.t * value (c z) (H.inside hz) (1+H.w) =
      value (c z) (H.inside hz) H.t := by
  cases z with
  | zero =>
    have eq : ∀ h : origin (c (-0)) ∈ H.B, value (c (-0)) (H.inside h) H.t = 0 := by
      rw [neg_zero]; exact fun _ => H.zeroT
    exact (congrArg (· * value (c 0) (H.inside hz) (1+H.w)) (eq hn)).trans
      ((zero_mul _).trans H.zeroT.symm)
  | some x y h =>
    simp only [Affine.Point.neg_some] at hn ⊢
    obtain ⟨yw,xw⟩ := H.change x y h (H.inside hz)
    obtain ⟨yv,xv⟩ := H.change x _ ((Affine.nonsingular_neg ..).mpr h) (H.inside hn)
    conv_lhs at yv => lhs; rw [Shift.negative]
    rw [← xw,← xv,map_add,map_one,mul_assoc]
    congr 1
    rw [← yw,← add_one_mul,← mul_assoc,mul_comm _ (y+1),yv,one_mul]

variable (D : PointFrames p c L)

theorem frame_parameter (z : Points k) (ne : z ≠ 0) (hz : origin (c z) ∈ H.B) :
    value (c z) (H.inside hz) H.t * (H.bases D).ev z hz H.e = 1 := by
  have eq := H.ev_overlap (H.bases D) z ((H.on_affine z).mpr ne) hz
  rw [H.affine_one,localSection,PointFrames.ev_mul,restrict_value] at eq
  exact eq.symm

theorem neg_frame (z : Points k) (hz : origin (c z) ∈ H.B)
    (hn : origin (c (-z)) ∈ H.B) :
    (H.bases D).ev z hz (X.presheaf.map (homOfLE H.inside).op (1+H.w) • H.e) =
    (H.bases D).ev (-z) hn H.e := by
  rw [PointFrames.ev_mul,restrict_value]
  by_cases h : z = 0
  · subst z
    revert hn
    rw [neg_zero,map_add,map_one,H.zeroW,add_zero,one_mul]
    intro
    rfl
  have en := H.frame_parameter D (-z) (neg_ne_zero.mpr h) hn
  have nz : value (c (-z)) (H.inside hn) H.t ≠ 0 := by
    intro he
    rw [he,zero_mul] at en
    exact zero_ne_one en
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,H.neg_parameter z hz hn,H.frame_parameter D z h hz,en]

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
