import ACSP.ReflectionRoot
import ACSP.SiegelDilation

/-! # The two unipotents and the torus on one symplectic plane -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open ReflectionRoot
variable (i : I)
local notation "A" => ReflectionRoot.first (P := K) i
local notation "B" => (1 - (A))

def param (t : K) : symmetricSpace I K :=
  ⟨t • A,(show (A).IsSymm from diagonal_transpose _).smul t⟩

def x (i : I) (t : K) := upperShear (param i t)
def y (i : I) (t : K) := lowerShear (param i t)

theorem conjugate_x (t : K) :
    swap I (1:K) * x i (-t) * (swap I (1:K))⁻¹ = y i t := by
  have h : (t • A).IsSymm := (show (A).IsSymm from diagonal_transpose _).smul t
  have e := swap_shear (one_ne_zero : (1:K) ≠ 0) _ h
  have a : ((1:K)⁻¹ * -(1:K)⁻¹) • t • A = (-t) • A := by
    rw [inv_one,one_mul,smul_smul,neg_one_mul]
  have eq : upper _ (h.smul ((1:K)⁻¹ * -(1:K)⁻¹)) = x i (-t) := by
    apply Subtype.ext
    exact congrArg (fun C => fromBlocks 1 C 0 1) a
  rw [eq] at e
  exact mul_inv_eq_iff_eq_mul.mpr e

def w (i : I) (t : Kˣ) := x i t.val * y i (-t.inv) * x i t.val
def h (i : I) (t : Kˣ) := w i t * w i (-1)

theorem w_matrix (t : Kˣ) :
    (w i t).val = fromBlocks B (t.val • A) ((-t.inv) • A) B := by
  change fromBlocks 1 (t.val • A) 0 1 * fromBlocks 1 0 ((-t.inv) • A) 1 *
    fromBlocks 1 (t.val • A) 0 1 = _
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp [smul_smul,idempotent,Matrix.add_mul,neg_smul]
  constructor <;> abel

theorem h_matrix (t : Kˣ) :
    (h i t).val = fromBlocks (B + t.val • A) 0 0 (B + t.inv • A) := by
  change (w i t).val * (w i (-1:Kˣ)).val = _
  rw [w_matrix,w_matrix,fromBlocks_multiply]
  simp [ReflectionRoot.complement,ReflectionRoot.reverse,ReflectionRoot.orthogonal,idempotent,add_comm]

theorem h_mul (a b : Kˣ) : h i a * h i b = h i (a*b) := by
  apply Subtype.ext
  change (h i a).val * (h i b).val = (h i (a*b)).val
  rw [h_matrix,h_matrix,h_matrix,fromBlocks_multiply]
  simp [Matrix.add_mul,Matrix.mul_add,ReflectionRoot.complement,ReflectionRoot.reverse,
    ReflectionRoot.orthogonal,idempotent,smul_smul,mul_comm]

end RankOne

end
end ACSP.Sp

