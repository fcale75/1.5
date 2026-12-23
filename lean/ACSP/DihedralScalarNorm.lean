import ACSP.DihedralPureEmbedding

/-! # The scalar matrix of multiplier p -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}
variable {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m

def beta (u : O) := 1 + u + u

omit [StarRing O] in
theorem beta_formula (u : O) : beta u = 1 + 2*u := by rw [beta,two_mul,add_assoc]

theorem beta_norm (u : D) {p n : ℕ} (pure : star u = -u) (sq : u*u = -(n : D))
    (eq : p = 1 + 4*n) : star (beta u) * beta u = (p : D) := by
  rw [beta,star_add,star_add,star_one,pure,eq,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  simp only [add_mul,mul_add,one_mul,mul_one,neg_mul,sq,neg_neg]
  rw [show (4 : ℕ) = 1+1+1+1 by decide]
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  abel

theorem scalar_multiplier (b : D) {p : ℕ} (h : star b * b = (p : D)) (m : ℕ) :
    (Matrix.scalar (Fin 3 ⊕ Fin m) b)ᴴ * theta D m * Matrix.scalar _ b =
      p • theta D m := by
  have adj : (Matrix.scalar (Fin 3 ⊕ Fin m) b)ᴴ = Matrix.scalar _ (star b) := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,apply_ite star,eq_comm]
  rw [adj,Matrix.scalar_apply,Matrix.scalar_apply]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  simp only [theta,of_apply]
  split <;> simp [h,nsmul_eq_mul]

theorem map_scalar (ι : OrderEmbedding O D) (u : O) :
    ι.inc.mapMatrix (Matrix.scalar I u) = Matrix.scalar I (ι.inc u) := by
  ext i j
  simp [RingHom.mapMatrix_apply,Matrix.scalar_apply,Matrix.diagonal_apply,apply_ite ι.inc]

end
end ACSP.Hermitian.Form.UnitPair.Frame
