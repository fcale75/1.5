import ACSP.RealFrameGroup

/-! # Lifting a path of vectors with fixed nonzero length -/
namespace ACSP.FrameLift
open Set Topology
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

theorem Motion.reach_in {π : E → X} (M : Motion π)
    (e : E) (x : X) (S : Set X) (path : JoinedIn S (π e) x) :
    ∃ b : E, JoinedIn (π ⁻¹' S) e b ∧ π b = x := by
  obtain ⟨p,hp⟩ := path
  let P := fun s => ∃ b : E, JoinedIn (π ⁻¹' S) e b ∧ π b = p s
  have start : P 0 := ⟨e,JoinedIn.refl (show π e ∈ S from p.source ▸ hp 0),p.source.symm⟩
  suffices P 1 by simpa [P] using this
  apply M.propagate (fun z : unitInterval × Unit => p z.1) (p.continuous.comp continuous_fst) P start
  intro r s h hr
  obtain ⟨b,k,hb⟩ := hr
  let f := fun u => M.move (p r,p (Icc.convexComb r s u)) b
  have c : Continuous f := M.motion_ct continuous_const
    (p.continuous.comp (Icc.continuous_convexComb r s)) continuous_const (fun u => h u ())
  have z : f 0 = b := by simp [f,M.fixed]
  have eq (u) : π (f u) = p (Icc.convexComb r s u) := M.lift _ _ (h u ()) b hb
  refine ⟨f 1,k.trans ⟨⟨⟨f,c⟩,z,rfl⟩,fun u => ?_⟩,by simpa using eq 1⟩
  change π (f u) ∈ S
  rw [eq]
  exact hp _

end ACSP.FrameLift

namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
local notation "j" => algebraMap ℝ D

variable [DecidableEq I] (i : I)
local notation "X" => shell B d i
def shellVal (x : X) : V := x.val
local notation "v" => shellVal B d i

def axisImage (g : G) : X := ⟨act g (basis i), by
  refine ((model _ _ g).property _ _).trans ?_
  rw [gram_eq]
  simp [gramMatrix]⟩

omit [DecidableEq I] in
theorem constant_length (x y : X) : (H).h (v x) (v x) = (H).h (v y) (v y) :=
  x.property.trans y.property.symm

omit [DecidableEq I] in
theorem axis_unit (x : X) : IsUnit (denom B d v x x) := by
  rw [denom,Form.add_right,shellVal,x.property,← map_add,← two_mul]
  exact IsUnit.map _ ((isUnit_iff_ne_zero.mpr two_ne_zero).mul (d i).isUnit)

local notation "eq" => constant_length B d i
variable [ContinuousStar D] [CompleteSpace D]

def axisMotion : FrameLift.Motion (axisImage B d i) where
  U := {p : X × X | IsUnit (denom B d v p.1 p.2)}
  op := denom_open B d v continuous_subtype_val
  diag := axis_unit B d i
  move p g := turn B d v eq p.1 p.2 * g
  fixed x g := by rw [turn_same,one_mul]
  lift x y h g hg := by
    apply Subtype.ext
    change act (turn B d v eq x y * g) (basis i) = _
    have a : act g (basis i) = x.val := congrArg Subtype.val hg
    rw [act_mul,a]
    exact turn_vector B d v eq h (axis_unit B d i x)
  ct := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have c := turn_ct B d v eq continuous_subtype_val (p := z.1) hz.1 (axis_unit B d i z.1.1)
    exact (c.comp (f := Prod.fst) continuous_fst.continuousAt).mul continuous_snd.continuousAt

end
end ACSP.Arithmetic.RealIsometries
