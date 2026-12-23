import ACSP.HurwitzSplitRotation

/-! # Choosing the polynomial generator from the additive character

At three take the value at one. At five write that value as z
and take a = 1/(1+z). The fifth cyclotomic equation gives
z(1+z)³ = 1, hence a³ = z and a⁴ = 1+a.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

open Words Presentation LevelSpace
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]

omit [CharP k 2] in
theorem prime_value (D : Formulas (ZMod p) k) :
    (D.ψ 1 : k)^p = 1 ∧ (D.ψ 1 : k) ≠ 1 := by
  constructor
  · rw [← psi_nat,ZMod.natCast_self,D.at_zero,Units.val_one]
  intro one
  obtain ⟨x,hx⟩ := D.nt
  apply hx
  apply Units.ext
  rw [← ZMod.natCast_zmod_val x,psi_nat,one,one_pow,Units.val_one]

omit [CharP k 2] in
theorem third_root (D : Formulas (ZMod 3) k) :
    (D.ψ 1 : k)^2 + (D.ψ 1 : k) + 1 = 0 := by
  obtain ⟨h,ne⟩ := prime_value D
  apply (mul_eq_zero.mp (show ((D.ψ 1 : k)-1)*((D.ψ 1 : k)^2+(D.ψ 1 : k)+1) = 0 from
    (by linear_combination h))).resolve_left (sub_ne_zero.mpr ne)

def fifth_digit (D : Formulas (ZMod 5) k) : k := (1+(D.ψ 1 : k))⁻¹

theorem fifth_generator (D : Formulas (ZMod 5) k) :
    fifth_digit D ^ 4 = 1+fifth_digit D ∧ (D.ψ 1 : k) = fifth_digit D ^ 3 := by
  let z := (D.ψ 1 : k)
  obtain ⟨h,ne⟩ := prime_value D
  change z^5 = 1 at h
  have rel : z^4+z^3+z^2+z+1 = 0 := by
    have eq : (z-1)*(z^4+z^3+z^2+z+1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne)
  have prod : z*(1+z)^3 = 1 := by
    rw [pow_succ,CharTwo.add_sq,one_pow]
    have e : z^4+z^3+z^2+z = 1 := by
      exact add_right_cancel (rel.trans (CharTwo.add_self_eq_zero 1).symm)
    linear_combination e
  have nz : 1+z ≠ 0 := by
    intro e
    simp [e] at prod
  have eq : z = fifth_digit D^3 := by
    change z = ((1+z)⁻¹)^3
    rw [inv_pow,← one_div]
    exact (eq_div_iff (pow_ne_zero 3 nz)).mpr prod
  refine ⟨?_,eq⟩
  have unit : (1+z)*fifth_digit D = 1 := mul_inv_cancel₀ nz
  rw [pow_succ,← eq,← unit,add_mul,one_mul,add_comm,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]

theorem fifth_twist (D : Formulas (ZMod 5) k) :
    (fifth_digit D ^ 5)^2 + fifth_digit D ^ 5 + 1 = 0 := by
  have e : fifth_digit D ^ 5 = fifth_digit D + fifth_digit D ^ 2 := by
    rw [pow_succ,(fifth_generator D).1,add_mul,one_mul,sq]
  rw [e,CharTwo.add_sq,← pow_mul,show 2*2 = 4 from rfl,(fifth_generator D).1]
  have two (u : k) : u + u = 0 := CharTwo.add_self_eq_zero u
  linear_combination two (fifth_digit D ^ 2) + two (fifth_digit D) + two 1

end
end ACSP.Hurwitz.FiniteModel
