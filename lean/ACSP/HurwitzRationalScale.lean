import ACSP.HurwitzRightScale

/-! # A rational similarity of multiplier p and its effect on the rows -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel
open Hermitian Hermitian.QuaternionModel
open scoped Matrix
local notation "G₀" => Form.group (hamilton.hermitian signature)
local notation "V₀" => Fin 3 → Q

namespace PrimeScalar
variable {p : ℕ} [Fact p.Prime] (B : PrimeScalar p)

def multiplier (p : ℕ) [Fact p.Prime] : ℚˣ :=
  Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def unit : Qˣ where
  val := B.b
  inv := (multiplier p).inv • star B.b
  val_inv := by
    rw [mul_smul_comm,B.norm,← map_natCast (algebraMap ℚ Q),Algebra.smul_def,← map_mul]
    exact (congrArg (algebraMap ℚ Q) (multiplier p).inv_val).trans (map_one _)
  inv_val := by
    rw [smul_mul_assoc,B.rev,← map_natCast (algebraMap ℚ Q),Algebra.smul_def,← map_mul]
    exact (congrArg (algebraMap ℚ Q) (multiplier p).inv_val).trans (map_one _)

theorem unit_norm : B.unit.val * star B.unit.val = algebraMap ℚ Q (multiplier p).val :=
  B.norm.trans (map_natCast (algebraMap ℚ Q) p).symm

def rational : (G₀) ≃* (G₀) :=
  hamilton.scalarAction signature B.unit B.unit_norm

theorem action (g : G₀) (x : V₀) :
    (B.rational g).val (fun m => x m * B.b) = fun m => g.val x m * B.b :=
  hamilton.scalar_act signature B.unit B.unit_norm g x

theorem relation (g : G₀) : Linked B.b (rowMatrix g) (rowMatrix (B.rational g)) := by
  intro m n
  have e := B.action g (Pi.single m 1)
  rw [← rowMatrix_act,← rowMatrix_act] at e
  have h : (fun l => (Pi.single m (1 : Q) : V₀) l * B.b) = Pi.single m B.b := by
    funext l
    simp [Pi.single_apply,ite_mul]
  rw [h] at e
  simpa [single_vecMul] using (congrFun e n).symm

end PrimeScalar

end
end ACSP.Hurwitz.Arithmetic
