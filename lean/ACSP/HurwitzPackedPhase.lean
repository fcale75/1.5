import ACSP.HurwitzPackedWeight

/-! # The phase of an entry in the split coordinates -/
namespace ACSP.Hurwitz.FiniteModel
open Formula Matrix
noncomputable section
variable {p : ℕ} (hp : p = 3 ∨ p = 5)

theorem cast_dot (u v : Point) :
    (dot u v : ZMod p) = vectorOfPoint p u ⬝ᵥ vectorOfPoint p v := by
  simp [dot,dotProduct,Fin.sum_univ_succ,vectorOfPoint,add_assoc]

def residue (p : ℕ) (u v : ℕ) := ((u + p - v % p) * ((p+1)/2)) % p

theorem third_half : (2:ZMod 3) = 1/2 := (eq_div_iff (by decide)).mpr (by decide)
theorem fifth_half : (3:ZMod 5) = 1/2 := (eq_div_iff (by decide)).mpr (by decide)

variable [Fact p.Prime]

include hp in
theorem cast_residue (u v : ℕ) :
    (residue p u v : ZMod p) = ((u : ZMod p)-v)/2 := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have le : v%p ≤ u+p := le_trans (Nat.mod_lt _ pos).le (Nat.le_add_left _ _)
  have half : (((p+1)/2 : ℕ) : ZMod p) = 1/2 := by
    rcases hp with rfl|rfl
    · exact third_half
    exact fifth_half
  rw [residue,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub le,Nat.cast_add,ZMod.natCast_self,
    add_zero,ZMod.natCast_mod,half,mul_one_div]

variable {k : Type} [Field k] (D : Formulas (ZMod p) k)

theorem psi_nat (m : ℕ) : (D.ψ (m : ZMod p) : k) = (D.ψ 1 : k)^m := by
  induction m with
  | zero => simp [D.at_zero]
  | succ m ih => rw [Nat.cast_succ,D.add,Units.val_mul,ih,pow_succ]

variable [CharP k 2] (a : k) (poly : a^degree p = 1+a)
    (psi : (D.ψ 1 : k) = a^(if p = 3 then 1 else 3))

include hp poly psi in
theorem phase_digit (j : ℕ) (u v c e : Point) :
    let w := weight p j (residue p (dot e c) (dot v u))
    w < 2^degree p ∧ readDigit a (degree p) w =
      (a^(if p = 3 then 1 else 5) * a^j) *
        (D.ψ (((vectorOfPoint p e ⬝ᵥ vectorOfPoint p c) -
          (vectorOfPoint p v ⬝ᵥ vectorOfPoint p u))/2) : k) := by
  dsimp only
  rw [← cast_dot,← cast_dot,← cast_residue hp,psi_nat,psi]
  exact weight_digit a hp poly _ _

end
end ACSP.Hurwitz.FiniteModel
