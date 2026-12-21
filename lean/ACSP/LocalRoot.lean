import ACSP.PrimeDivisor
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

/-!
# Large primes admitting a local root

Exclude the prime divisors of the resultant of f and its derivative.
Every root modulo any remaining prime lifts to the local field.
-/
namespace ACSP.Auxiliary
open Polynomial

variable {f : ℤ[X]} {t : ℕ}

theorem resultant_nonzero (sep : (f.map (algebraMap ℤ ℚ)).Separable) :
    f.resultant f.derivative ≠ 0 := by
  have inj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  unfold Separable at sep
  rw [derivative_map] at sep
  have h := resultant_ne_zero _ _ sep
  rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,
    resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])

theorem simple_mod (hd : 0 < f.natDegree)
    (big : (f.resultant f.derivative).natAbs < t)
    (sep : (f.map (algebraMap ℤ ℚ)).Separable)
    {b : ℤ} (h : (t:ℤ) ∣ f.eval b) : ¬(t:ℤ) ∣ f.derivative.eval b := by
  intro bad
  obtain ⟨p,q,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl
    (Or.inl hd.ne')
  have eq := congrArg (eval b) e
  rw [eval_add,eval_mul,eval_mul,eval_C] at eq
  have d : (t:ℤ) ∣ f.resultant f.derivative := eq ▸
    dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left bad _)
  have pos := Int.natAbs_pos.mpr (resultant_nonzero sep)
  exact big.not_ge (Nat.le_of_dvd pos (Int.natCast_dvd.mp d))

theorem local_root [Fact t.Prime] {b : ℤ} (h : (t:ℤ) ∣ f.eval b)
    (simple : ¬(t:ℤ) ∣ f.derivative.eval b) :
    ∃ x : ℚ_[t], aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by
  have norm : ‖aeval (algebraMap ℤ ℤ_[t] b) f‖ <
      ‖aeval (algebraMap ℤ ℤ_[t] b) f.derivative‖ ^ 2 := by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval,aeval_algebraMap_apply_eq_algebraMap_eval]
    have one : ‖(↑(f.derivative.eval b) : ℤ_[t])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _)
        (le_of_not_gt fun hn => simple ((PadicInt.norm_int_lt_one_iff_dvd _).mp hn))
    change ‖(↑(f.eval b) : ℤ_[t])‖ < ‖(↑(f.derivative.eval b) : ℤ_[t])‖ ^ 2
    rw [one,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr h
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨algebraMap ℤ_[t] ℚ_[t] z,?_⟩
  rw [aeval_map_algebraMap,aeval_algebraMap_apply,hz,map_zero]

theorem large_local_root (hd : 0 < f.natDegree)
    (sep : (f.map (algebraMap ℤ ℚ)).Separable) (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ ∃ x : ℚ_[t],
      aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by
  obtain ⟨t,hp,big,b,d⟩ := prime_divisor f hd (max n (f.resultant f.derivative).natAbs)
  let _ : Fact t.Prime := ⟨hp⟩
  exact ⟨t,inferInstance,(max_lt_iff.mp big).1,
    local_root d (simple_mod hd (max_lt_iff.mp big).2 sep d)⟩

end ACSP.Auxiliary
