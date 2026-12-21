import ACSP.ChartGluing
import ACSP.CurveChartSection

/-! # Construct the degree-one line from the coordinates of the cubic -/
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

structure CubicCharts (p : X ⟶ Spec (CommRingCat.of k)) [CharP k 2]
    (c : Points k → (Spec (CommRingCat.of k) ⟶ X)) where
  A : X.Opens
  off : origin (c 0) ∉ A
  on : ∀ x y h, origin (c (.some x y h)) ∈ A
  xCoord : Γ(X,A)
  yCoord : Γ(X,A)
  affine : ∀ x y h, value (c (.some x y h)) (on x y h) xCoord = x ∧
    value (c (.some x y h)) (on x y h) yCoord = y
  W : X.Opens
  aff : IsAffineOpen W
  mem : origin (c 0) ∈ W
  t : Γ(X,W)
  w : Γ(X,W)
  gen : Subring.closure (insert t (insert w (Set.range (scalars p W)))) = ⊤
  cubic : w * (1+w) = t^3
  zeroT : value (c 0) mem t = 0
  zeroW : value (c 0) mem w = 0
  change : ∀ x y h, ∀ hy : origin (c (.some x y h)) ∈ W,
    y * value (c (.some x y h)) hy w = 1 ∧
    x * value (c (.some x y h)) hy w = value (c (.some x y h)) hy t

namespace CubicCharts
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
  (H : CubicCharts p c)

theorem near : origin (c 0) ∈ X.basicOpen (1+H.w) := by
  by_contra bad
  have h := (RationalValue.basic (c 0) H.mem _).mp bad
  rw [map_add,map_one,H.zeroW,add_zero] at h
  exact one_ne_zero h

variable [JacobsonSpace X]
  (cover : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (c x) = z)

include cover in
theorem overlap : H.A ⊓ X.basicOpen (1+H.w) ≤ X.basicOpen H.t := by
  let V := H.A ⊓ X.basicOpen (1+H.w)
  intro z hz
  by_contra bad
  have ne : ((V : Set X) ∩ (X.basicOpen H.t : Set X)ᶜ).Nonempty := ⟨z,hz,bad⟩
  obtain ⟨u,hu,cl⟩ := nonempty_inter_closedPoints ne
    (V.isOpen.isLocallyClosed.inter (X.basicOpen H.t).isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨q,rfl⟩ := cover u cl
  cases q with
  | zero => exact H.off hu.1.1
  | some x y h =>
    have m := X.basicOpen_le (1+H.w) hu.1.2
    have zero := (RationalValue.basic _ m H.t).mp hu.2
    have nz : value _ m (1+H.w) ≠ 0 := fun e => (RationalValue.basic _ m _).mpr e hu.1.2
    have eq := congrArg (value _ m) H.cubic
    rw [map_mul,map_pow,zero,zero_pow (by decide : (3 : ℕ) ≠ 0)] at eq
    have w0 := (mul_eq_zero.mp eq).resolve_right nz
    have yw := (H.change x y h m).1
    rw [w0,mul_zero] at yw
    exact zero_ne_one yw

include H cover in
theorem line : ∃ L : X.Modules, Nonempty (OriginChart p c L) := by
  have ht := unit_on_smaller H.t (H.overlap cover)
  obtain ⟨L,a,b,ha,hb,tr⟩ := TwoCharts.glue ht
  exact ⟨L,⟨⟨H.A,H.off,H.on,H.xCoord,H.yCoord,H.affine,H.W,H.aff,H.mem,H.t,H.w,
      H.gen,H.cubic,H.zeroT,H.zeroW,H.change,a,ha,X.basicOpen (1+H.w),H.near,le_rfl,b,hb,tr⟩⟩⟩

end CubicCharts
end
end ACSP.Inversion.ProjectivePair.Cech
