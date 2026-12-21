import ACSP.CurveChartDivision

/-! # Gluing the section cutting out the origin -/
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


def IsSection (u : Sections p L ⊤) : Prop :=
  LocalFrameMap.res L (show H.A ≤ ⊤ from le_top) u = H.a ∧
  LocalFrameMap.res L (show H.B ≤ ⊤ from le_top) u = H.localSection

variable (D : PointFrames p c L)

theorem ev_overlap (x : Points k) (ha : origin (c x) ∈ H.A) (hb : origin (c x) ∈ H.B) :
    D.ev x ha H.a = D.ev x hb H.localSection := by
  have mem : origin (c x) ∈ H.A ⊓ H.B := ⟨ha,hb⟩
  rw [← D.ev_restrict x inf_le_left mem H.a,H.overlap,D.ev_restrict]

include D in
theorem exists_section [AlgebraicGeometry.IsReduced X] [JacobsonSpace X] :
    ∃ u : Sections p L ⊤, H.IsSection u := by
  let f := fun x => if h : origin (c x) ∈ H.A then D.ev x h H.a else
    D.ev 0 H.near H.localSection
  have onA (x : Points k) (h : origin (c x) ∈ H.A) : f x = D.ev x h H.a :=
    dite_eq_left h
  have onB (x : Points k) (h : origin (c x) ∈ H.B) : f x = D.ev x h H.localSection := by
    cases x with
    | zero => exact dite_eq_right H.off
    | some x y g => exact (onA _ (H.on x y g)).trans (H.ev_overlap D _ _ h)
  have localRep : D.Represented f := by
    intro x
    cases x with
    | zero => exact ⟨H.B,H.near,H.localSection,fun y hy => (onB y hy).symm⟩
    | some x y h => exact ⟨H.A,H.on x y h,H.a,fun z hz => (onA z hz).symm⟩
  obtain ⟨u,hu⟩ := D.glue f localRep
  refine ⟨u,D.eq_of_ev _ _ fun x hx => ?_,D.eq_of_ev _ _ fun x hx => ?_⟩
  · rw [D.ev_restrict,hu,onA x hx]
  · rw [D.ev_restrict,hu,onB x hx]

variable {u : Sections p L ⊤} (hu : H.IsSection u)

include hu in
theorem zero_locus : D.ZeroLocus u := by
  constructor
  · rw [← D.ev_restrict 0 (show H.B ≤ ⊤ from le_top) H.near,hu.2,localSection,D.ev_mul,
      restrict_value,H.zeroT,zero_mul]
  intro x hx
  cases x with
  | zero => exact (hx rfl).elim
  | some x y h =>
    rw [← D.ev_restrict _ (show H.A ≤ ⊤ from le_top) (H.on x y h),hu.1]
    exact (D.ev_ne _ _ H.a).mpr ⟨_,le_rfl,H.on x y h,H.frameA⟩

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
