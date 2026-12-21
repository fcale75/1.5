import ACSP.FrameBlock

/-! # Local motion of a quaternionic frame with specified fixed vectors -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set Filter
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] [DecidableEq I]
    (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
variable (S : Finset I) (i : S)
local notation "X" => shell B (fun j : S => d j.val) i
local notation "E" => fixedOutside B d S
local notation "ax" => Pi.basisFun D I i.val
local notation "v₀" => vector B d S i
local notation "π₀" => orbit B d S i

theorem equal_length (x y : X) : (H).h (v₀ x) (v₀ x) = (H).h (v₀ y) (v₀ y) := by
  rw [vector_length,vector_length]

local notation "A₀" => equal_length B d S i

theorem self_unit (x : X) : IsUnit (denom B d v₀ x x) := by
  rw [denom,(H).add_right,vector_length,← map_add]
  apply IsUnit.map
  rw [← two_mul]
  exact (isUnit_iff_ne_zero.mpr two_ne_zero).mul (d i.val).isUnit

omit [Fintype I] in
theorem vector_ct : Continuous v₀ := (pad_ct S).comp continuous_subtype_val

theorem orbit_ct : Continuous π₀ := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (continuous_apply j.val).comp
    ((LocalIsometry.action B d).comp (continuous_subtype_val.prodMk continuous_const))

def shift (p : X × X) (g : E) : E :=
  ⟨turn B d v₀ A₀ p.1 p.2 * g.val,fun j hj => by
    rw [act_mul,g.property j hj]
    exact turn_fixes B d v₀ A₀ (vector_perp B d S i p.1 j hj) (vector_perp B d S i p.2 j hj)⟩

theorem shift_orbit (x y : X) (h : IsUnit (denom B d v₀ x y)) (g : E)
    (hg : π₀ g = x) : π₀ (shift B d S i (x,y) g) = y := by
  apply Subtype.ext
  apply pad_injective S
  change v₀ (π₀ (shift B d S i (x,y) g)) = v₀ y
  rw [orbit_eq]
  change act (turn B d v₀ A₀ x y * g.val) ax = _
  rw [act_mul,← orbit_eq B d S i g,hg,turn_vector B d v₀ A₀ h (self_unit B d S i x)]

variable [ContinuousStar D] [CompleteSpace D]

def frameMotion : FrameLift.Motion π₀ where
  U := {p : X × X | IsUnit (denom B d v₀ p.1 p.2)}
  op := denom_open B d v₀ (vector_ct B d S i)
  diag := self_unit B d S i
  move := shift B d S i
  fixed x g := by
    apply Subtype.ext
    change turn B d v₀ A₀ x x * g.val = g.val
    rw [turn_same,one_mul]
  lift := shift_orbit B d S i
  ct := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have c := turn_ct B d v₀ A₀ (vector_ct B d S i) (p := z.1) hz.1
      (self_unit B d S i z.1.1)
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (c.comp (f := Prod.fst) continuous_fst.continuousAt).mul
      (continuous_subtype_val.comp continuous_snd).continuousAt

end
end ACSP.Arithmetic.RealIsometries
