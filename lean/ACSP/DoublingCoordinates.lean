import ACSP.DoublingSquare

/-!
# The Cayley–Dickson coordinates of an Albert algebra

Let the doubling parameter be λ and the third coefficient of h be d.
Writing the skew part in terms of a single column gives the coefficient
λd in the square formula.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : F}

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]

structure Coordinates (F D O : Type) [Field F] [Ring D] [StarRing D] [Algebra F D]
    [NonAssocRing O] [Module F O] [StarRing O] where
  c : F
  pair : O ≃ₗ[F] D × D
  mul : ∀ x y, pair (x * y) =
    ((pair x).1 * (pair y).1 + c • (star (pair y).2 * (pair x).2),
      (pair y).2 * (pair x).1 + (pair x).2 * star (pair y).1)
  conj : ∀ x, pair (star x) = (star (pair x).1,-(pair x).2)
  unit : pair 1 = (1,0)

namespace Coordinates
variable (C : Coordinates F D O)

def join (A W : Mat D) : Mat O := Matrix.of fun i j => C.pair.symm (A i j,W i j)

def encode (d : F) (z : Mat D × Col D) := C.join z.1 (skew d z.2)

theorem join_pair (A W : Mat D) (i j : Fin 3) :
    C.pair (C.join A W i j) = (A i j,W i j) := C.pair.apply_symm_apply _

theorem join_square (A W : Mat D) :
    C.join A W * C.join A W = C.join (A * A + C.c • correction W) (mixed A W) := by
  ext i j
  apply C.pair.injective
  rw [C.join_pair,Matrix.mul_apply,map_sum]
  apply Prod.ext <;> simp only [C.mul,C.join_pair,Matrix.add_apply,Matrix.smul_apply,correction,mixed,
    Matrix.of_apply,Matrix.mul_apply,Finset.sum_add_distrib,Finset.smul_sum,
    Prod.fst_sum,Prod.snd_sum]

variable [CharZero F]
local notation "H" => gram (D := D) d

theorem encode_square (nd : d ≠ 0) {z : Mat D × Col D} (h : z.1ᴴ * H = H * z.1) :
    C.encode d z * C.encode d z = C.encode d (square B H (C.c*d) z) := by
  rw [encode,join_square,correction_eq B,mixed_eq B nd h,smul_smul]
  rfl

theorem move_square (nd : d ≠ 0) {z : Mat D × Col D} (h : z.1ᴴ * H = H * z.1)
    {g : (Mat D)ˣ} (hg : g.valᴴ * H * g.val = H) :
    C.encode d (act g z) * C.encode d (act g z) =
      C.encode d (act g (square B H (C.c*d) z)) := by
  rw [act_square B hg]
  exact C.encode_square B nd (act_hermitian hg h)

end Coordinates
end
end ACSP.Cayley.Double
