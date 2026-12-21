import ACSP.LocalWeilWild
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! # Primitive roots of p-power order and the uniformizer -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]

theorem small_value {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
  let y : ℤ_[p] := ⟨x,hx.le⟩
  obtain ⟨a,ha⟩ := (PadicInt.norm_lt_one_iff_dvd y).mp hx
  have e : x = (p : ℚ_[p]) * (a : ℚ_[p]) := by
    change (y : ℚ_[p]) = _
    rw [ha,PadicInt.coe_mul,PadicInt.coe_natCast]
  rw [e,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) a.property

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable {n : ℕ} {x : AlgebraicClosure K} (small : ‖(p : K)‖ < 1)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem root_product (hx : IsPrimitiveRoot x (p^(n+1))) :
    (∏ a ∈ primitiveRoots (p^(n+1)) Ω, (1-a)) = (p : Ω) := by
  have e := Polynomial.eval_one_cyclotomic_prime_pow (p := p) (R := Ω) n
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hx,Polynomial.eval_prod] at e
  simpa only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using e

include small in
theorem root_near_one (hx : IsPrimitiveRoot x (p^(n+1))) : ‖1-x‖ < 1 := by
  have hp : 0 < p^(n+1) := pow_pos (Fact.out : p.Prime).pos _
  have h : ‖∏ a ∈ primitiveRoots (p^(n+1)) Ω, (1-a)‖ < 1 := by
    rw [root_product hx,← map_natCast (algebraMap K Ω),norm_base]
    exact small
  rw [norm_prod] at h
  obtain ⟨a,ha,lt⟩ : ∃ a ∈ primitiveRoots (p^(n+1)) Ω, ‖1-a‖ < 1 := by
    by_contra! bad
    exact h.not_ge (Finset.one_le_prod₀ bad)
  have prim := (mem_primitiveRoots hp).mp ha
  obtain ⟨j,_,_,rfl⟩ := prim.isPrimitiveRoot_iff.mp hx
  have unit : ‖a‖ ≤ 1 := by
    by_contra! big
    have e := one_lt_pow₀ big hp.ne'
    rw [← norm_pow,prim.pow_eq_one,norm_one] at e
    exact lt_irrefl _ e
  simpa only [one_pow] using near_power norm_one.le unit lt j

include small in
theorem product_small {T : Finset Ω} (sub : T ⊆ primitiveRoots (p^(n+1)) Ω) (ht : T.Nonempty) :
    ‖∏ a ∈ T, (1-a)‖ < 1 := by
  classical
  have near (a) (ha : a ∈ T) : ‖1-a‖ < 1 :=
    root_near_one small ((mem_primitiveRoots (pow_pos (Fact.out : p.Prime).pos _)).mp (sub ha))
  obtain ⟨a,ha⟩ := ht
  rw [norm_prod,← Finset.mul_prod_erase _ _ ha]
  have le : (∏ i ∈ T.erase a, ‖1-i‖) ≤ 1 := Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun i hi => (near i (Finset.mem_of_mem_erase hi)).le)
  exact (mul_le_of_le_one_right (norm_nonneg _) le).trans_lt (near a ha)
end
end ACSP.LocalInertia
