import ACSP.IntegralNullLine

/-! # Joining two vectors with a prescribed pairing against a null vector

Interpolate within the affine hyperplane. Adding a multiple of the
null vector restores the prescribed length without changing the pairing.
-/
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

def correct (x : V) (a : D) (b : ℝ) (p : V) : V :=
  p + (j ((b - lengthSq B (fun k => (d k).val) p) / 2) * Ring.inverse a) • x

theorem correction (x : V) (xx : (H).h x x = 0) (a : D) (u : IsUnit a) (b : ℝ)
    (p : V) (hp : (H).h x p = a) :
    (H).h x (correct B d x a b p) = a ∧
    (H).h (correct B d x a b p) (correct B d x a b p) = j b := by
  let t := (b - lengthSq B (fun k => (d k).val) p) / 2
  let y := (j t * Ring.inverse a) • x
  have z : (H).h x y = 0 := by unfold y; rw [Form.mul_right,xx,zero_mul]
  have yy : (H).h y y = 0 := by
    change (H).h ((j t * Ring.inverse a) • x) y = 0
    rw [Form.mul,z,mul_zero]
  have yp : (H).h y p = j t := by
    unfold y
    rw [Form.mul,hp,mul_assoc,Ring.inverse_mul_cancel _ u,mul_one]
  have py : (H).h p y = j t := by rw [Form.symm,yp,B.star_scalar]
  change (H).h x (p+y) = a ∧ (H).h (p+y) (p+y) = j b
  rw [Form.add_right,hp,z,add_zero,Form.add,Form.add_right,Form.add_right,yy,
    yp,py,add_zero,← diagonal_scalar,← map_add,← map_add]
  exact ⟨rfl,congrArg j (by unfold t; ring)⟩

theorem correction_fixed (x : V) (a : D) (b : ℝ) {p : V} (hp : (H).h p p = j b) :
    correct B d x a b p = p := by
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  have e : lengthSq B (fun k => (d k).val) p = b := (j).injective ((diagonal_scalar B d p).trans hp)
  simp [correct,e]

variable [FiniteDimensional ℝ D] [ContinuousStar D]
theorem join_fixed (x : V) (xx : (H).h x x = 0) (a : D) (u : IsUnit a) (b : ℝ)
    {y z : V} (hy : (H).h y y = j b) (hz : (H).h z z = j b)
    (ay : (H).h x y = a) (az : (H).h x z = a) :
    JoinedIn {p : V | (H).h x p = a ∧ (H).h p p = j b} y z := by
  let p : ℝ → V := fun t => y + t • (z-y)
  have c : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have ct : Continuous (fun t => correct B d x a b (p t)) := by
    have h := (continuous_const (y := b) |>.sub ((length_ct B (fun k => (d k).val)).comp c)).div_const 2
    exact c.add (((continuous_algebraMap ℝ D |>.comp h).mul continuous_const).smul continuous_const)
  refine JoinedIn.ofLine ct.continuousOn ?_ ?_ ?_
  · simpa [p] using correction_fixed B d x a b hy
  · simpa [p,add_comm] using correction_fixed B d x a b hz
  rintro _ ⟨t,_,rfl⟩
  apply correction B d x xx a u b
  have e : t • (z-y) = j t • (z-y) := by funext k; exact Algebra.smul_def t ((z-y) k)
  unfold p
  rw [e,Form.add_right,Form.mul_right,Form.sub_right,ay,az,sub_self,zero_mul,add_zero]

end
end ACSP.Arithmetic.RealIsometries
