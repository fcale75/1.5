import ACSP.DihedralOrderAtPrime

/-! # At a maximal order there are no missing integral matrices with p-power denominators

Test each trace against a generating family of the order. Clearing a
p-power denominator gives an integer divisible by the same power in
the p-adic integers, hence already divisible in the ordinary integers.
-/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]

variable (B : QuaternionModel ℚ D) (S : Subalgebra ℤ D)
    (f : D →+* Matrix (Fin 2) (Fin 2) ℚ_[p])

theorem scalar_divisibility (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (n : ℕ) (z : ℤ)
    (e : (p^n) • scalarMatrix p M = (z : Matrix (Fin 2) (Fin 2) ℚ_[p])) :
    (p : ℤ)^n ∣ z := by
  apply (PadicInt.pow_p_dvd_int_iff n z).mp
  refine ⟨M 0 0,?_⟩
  apply (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from Subtype.val_injective)
  rw [map_intCast,map_mul,map_pow,map_natCast]
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ_[p] => X 0 0) e
  simp only [Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow,Matrix.intCast_apply,
    ite_true] at h
  exact h.symm

include B in
theorem integral_prime_trace (fg : S.toSubmodule.FG)
    (adj : ∀ x, f (star x) = (f x).adjugate)
    {x : D} (hx : x ∈ atPrime S f) :
    ∃ z : ℤ, x + star x = (z : D) := by
  obtain ⟨⟨n,hn⟩,M,hm⟩ := hx
  obtain ⟨z,hz⟩ := integral_trace B S fg hn
  rw [star_nsmul,← smul_add] at hz
  have e := congrArg f hz
  rw [map_nsmul,map_intCast,map_add,adj,← hm] at e
  have h : scalarMatrix p M.adjugate = (scalarMatrix p M).adjugate :=
    RingHom.map_adjugate (algebraMap ℤ_[p] ℚ_[p]) M
  obtain ⟨a,ha⟩ := scalar_divisibility (M+M.adjugate) n z (by rw [map_add,h]; exact e)
  have : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  refine ⟨a,?_⟩
  rw [ha,Int.cast_mul,Int.cast_pow,Int.cast_natCast,nsmul_eq_mul,Nat.cast_pow] at hz
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hz

include B in
theorem maximal_at_prime (maximal : MaximalOrder S)
    (adj : ∀ x, f (star x) = (f x).adjugate)
    (integral : ∀ x ∈ S, ∃ M, scalarMatrix p M = f x) :
    atPrime S f ≤ S := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  have le := le_atPrime S f integral
  apply maximal.2 _ _ le
  refine ⟨?_,fun x => ?_⟩
  · obtain ⟨k,b,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp maximal.1.1
    apply (dual_finite b gen maximal.1.2).of_le
    intro x hx
    apply Submodule.mem_pi.mpr
    intro i _
    have mem : b i ∈ S.toSubmodule := gen ▸ Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨z,hz⟩ := integral_prime_trace B S f maximal.1.1 adj
      ((atPrime S f).mul_mem hx (le mem))
    exact Submodule.mem_span_singleton.mpr ⟨z,by rw [zsmul_eq_mul,mul_one]; exact hz.symm⟩
  obtain ⟨a,na,ha⟩ := maximal.1.2 x
  exact ⟨a,na,le ha⟩

end
end ACSP.Hermitian.Orders
