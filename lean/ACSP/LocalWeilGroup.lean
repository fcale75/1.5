import ACSP.InertiaWildPower
import ACSP.InertiaReduction

/-! # The Weil group of the p-adic field as a subgroup of the product with the integers -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ


theorem near_power {L : Type} [NormedField L] [IsUltrametricDist L] {x y : L}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (near : ‖x-y‖ < 1) (n : ℕ) :
    ‖x^n-y^n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← sub_add_sub_cancel (x^n*x) (x^n*y) (y^n*y),← mul_sub,← sub_mul]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul,norm_pow]
    exact max_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hx)).trans_lt near)
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt ih)

theorem power_bound {L : Type} [NormedField L] {x : L} (h : ‖x‖ ≤ 1) {n : ℕ} :
    ‖x^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

def realizes (p : ℕ) [Fact p.Prime] (g : Galois ℚ_[p]) (a b : ℕ) : Prop :=
  ∀ x : AlgebraicClosure ℚ_[p], ‖x‖ ≤ 1 → ‖g x ^ (p^b) - x ^ (p^a)‖ < 1

theorem realizes.mul {g h : G} {a b c d : ℕ}
    (hg : realizes p g a b) (hh : realizes p h c d) : realizes p (g*h) (a+c) (b+d) := by
  intro x hx
  change ‖g (h x) ^ (p^(b+d)) - x ^ (p^(a+c))‖ < 1
  rw [pow_add,add_comm a,pow_add,pow_mul,pow_mul]
  have hy := norm_act h x |>.trans_le hx
  have hz := norm_act g (h x) |>.trans_le hy
  have e := near_power (power_bound hz) (power_bound hy)
    (hg (h x) hy) (p^d)
  have f := near_power (power_bound hy) (power_bound hx)
    (hh x hx) (p^a)
  rw [← pow_mul,mul_comm,pow_mul] at f
  rw [← sub_add_sub_cancel _ ((h x ^ p ^ a) ^ p ^ d) _]
  exact (norm_add_le_max _ _).trans_lt (max_lt e f)

theorem realizes.inv {g : G} {a b : ℕ} (hg : realizes p g a b) : realizes p g⁻¹ b a := by
  intro x hx
  have e := hg (g.symm x) ((norm_act g.symm x).trans_le hx)
  rw [AlgEquiv.apply_symm_apply,norm_sub_rev] at e
  exact e

/-- The integer records the power of arithmetic Frobenius on residues.
Writing it as a difference avoids choosing a lift of inverse Frobenius. -/
def weil (p : ℕ) [Fact p.Prime] : Subgroup (Galois ℚ_[p] × Multiplicative ℤ) where
  carrier := {z | ∃ a b : ℕ, z.2.toAdd = (a : ℤ) - b ∧ realizes p z.1 a b}
  one_mem' := ⟨0,0,by simp,by intro x _; change ‖x^(p^0)-x^(p^0)‖ < 1; simp⟩
  mul_mem' := by
    rintro g h ⟨a,b,e,hg⟩ ⟨c,d,f,hh⟩
    refine ⟨a+c,b+d,?_,hg.mul hh⟩
    change g.2.toAdd + h.2.toAdd = _
    rw [e,f]
    omega
  inv_mem' := by
    rintro g ⟨a,b,e,hg⟩
    exact ⟨b,a,by change -g.2.toAdd = _; rw [e,neg_sub],hg.inv⟩

end
end ACSP.LocalInertia
