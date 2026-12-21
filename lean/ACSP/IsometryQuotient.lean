import ACSP.IsometryPencil

/-! # The quotient of the two invertible linear combinations -/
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

def good (g : G) (a b : ℝ) := IsUnit (op g a b) ∧ IsUnit (op g b a)

def quotientOp (g : G) (a b : ℝ) : E :=
  op g b a * Ring.inverse (op g a b)

omit [DecidableEq I] in
theorem quotient_exists (g : G) (a b : ℝ) (h : good g a b) :
    ∃ k : G, ∀ x, act k x = quotientOp g a b x := by
  let p := LinearEquiv.ofBijective (pencil g a b) (bijective g a b h.1)
  let q := LinearEquiv.ofBijective (pencil g b a) (bijective g b a h.2)
  have preserve : (H).Preserves (p.symm.trans q) := by
    intro x y
    obtain ⟨x,rfl⟩ := p.surjective x
    obtain ⟨y,rfl⟩ := p.surjective y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,p.symm_apply_apply,p.symm_apply_apply]
    exact same_form g a b x y
  refine ⟨(model B d).symm ⟨p.symm.trans q,preserve⟩,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := p.surjective x
  change q (p.symm (p y)) = quotientOp g a b (op g a b y)
  rw [p.symm_apply_apply,← mul_apply_eq_comp,quotientOp,mul_assoc,Ring.inverse_mul_cancel _ h.1,
    mul_one]
  rfl

open Classical in
def quotient (g : G) (a b : ℝ) : G :=
  if h : good g a b then (quotient_exists g a b h).choose else 1

omit [DecidableEq I] in
theorem quotient_apply {g : G} {a b : ℝ} (h : good g a b) (x : V) :
    act (quotient g a b) x = quotientOp g a b x := by
  unfold quotient
  split
  · exact (quotient_exists g a b h).choose_spec x
  contradiction

theorem quotient_ext {g k : G} {a b : ℝ} (h : good g a b)
    (eq : ∀ x, quotientOp g a b x = act k x) : quotient g a b = k := by
  apply rows_injective
  funext i
  exact (quotient_apply h _).trans (eq _)

theorem quotient_center {a b : ℝ} (e : a + b = 1) : quotient (1:G) a b = 1 := by
  apply quotient_ext
  · simp [good,op_one _ _ e,op_one _ _ ((add_comm _ _).trans e)]
  intro x
  rw [quotientOp,op_one a b e,op_one b a ((add_comm _ _).trans e),Ring.inverse_one,mul_one]
  rfl

theorem quotient_start (g : G) (a : ℝ) (h : good g a a) : quotient g a a = 1 := by
  apply quotient_ext h
  intro x
  rw [quotientOp,Ring.mul_inverse_cancel _ h.1]
  rfl

theorem quotient_finish (g : G) (h : good g 1 0) : quotient g 1 0 = g := by
  have id : op g 1 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [op_apply,one_smul,zero_smul,add_zero]
    rfl
  apply quotient_ext h
  intro x
  rw [quotientOp,id,Ring.inverse_one,mul_one,op_apply,zero_smul,one_smul,zero_add]

end IsometryPath
end
end ACSP.Arithmetic
