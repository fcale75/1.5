import ACSP.RealIsometries
import Mathlib.Analysis.Normed.Ring.Units

/-! # Two linear combinations with the same Hermitian form -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Topology Filter Set
noncomputable section
namespace IsometryPath
variable {D I : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] [Fintype I] [DecidableEq I]
    {B : QuaternionModel ℝ D} {d : I → ℝˣ}
local notation "V" => (I → D)
local notation "G" => LocalIsometry B d
local notation "H" => B.hermitian d
local notation "E" => (V →L[ℝ] V)
open LocalIsometry

def pencil (g : G) (a b : ℝ) : V →ₗ[D] V :=
  a • LinearMap.id + b • (model B d g).val.toLinearMap

def op (g : G) (a b : ℝ) : E :=
  ((pencil g a b).restrictScalars ℝ).toContinuousLinearMap

omit [DecidableEq I] in
theorem op_apply (g : G) (a b : ℝ) (x : V) :
    op g a b x = a • x + b • act g x := rfl

omit [DecidableEq I] in
theorem op_one (a b : ℝ) (e : a + b = 1) : op (1:G) a b = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [op_apply,act_one,← add_smul,e,one_smul]
  rfl

theorem op_continuous {X : Type} [TopologicalSpace X] {g : X → G} {a b : X → ℝ}
    (cg : Continuous g) (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun t => op (g t) (a t) (b t)) := by
  apply continuous_clm_apply.mpr
  intro x
  exact (ca.smul continuous_const).add
    (cb.smul ((LocalIsometry.action B d).comp (cg.prodMk continuous_const)))

omit [FiniteDimensional ℝ D] [DecidableEq I] in
theorem scaled (a b : ℝ) (x y : V) :
    (H).h (a • x) (b • y) = (a*b) • (H).h x y := by
  rw [← IsScalarTower.algebraMap_smul D a,← IsScalarTower.algebraMap_smul D b,
    (H).mul,(H).mul_right,B.star_scalar,← Algebra.commutes b,← mul_assoc,
    ← map_mul,Algebra.smul_def]

omit [DecidableEq I] in
theorem same_form (g : G) (a b : ℝ) (x y : V) :
    (H).h (op g b a x) (op g b a y) = (H).h (op g a b x) (op g a b y) := by
  have h : (H).h (act g x) (act g y) = (H).h x y := (model B d g).property _ _
  simp only [op_apply,(H).add,(H).add_right,scaled,h,mul_comm b a]
  abel

omit [DecidableEq I] in
theorem bijective (g : G) (a b : ℝ) (h : IsUnit (op g a b)) : Function.Bijective (pencil g a b) := by
  have l : Function.LeftInverse (Ring.inverse (op g a b) : E) (pencil g a b) := by
    intro x
    change Ring.inverse (op g a b) (op g a b x) = x
    rw [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ h]
    rfl
  have r : Function.RightInverse (Ring.inverse (op g a b) : E) (pencil g a b) := by
    intro x
    change op g a b (Ring.inverse (op g a b) x) = x
    rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ h]
    rfl
  exact ⟨l.injective,r.surjective⟩

end IsometryPath
end
end ACSP.Arithmetic
