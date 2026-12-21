import ACSP.CurveDivisionMatrix

/-! # Representing vectors modulo the integral lattice by integer numerators -/
namespace ACSP.Inversion.HamiltonCurve
open Module Filter Topology
open scoped Classical Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {p : ℕ}

namespace DivisionBasis
variable (T : DivisionBasis k p)

variable [hp : Fact p.Prime]
local notation "O" => PadicInt.subring p


theorem integral_fraction (a : ℤ_[p]) (n : ℕ) :
    a.val / (p : ℚ_[p])^n ∈ O ↔ PadicInt.toZModPow n a = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  have nz : (p : ℚ_[p])^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  constructor
  · intro h
    let z : ℤ_[p] := ⟨_,h⟩
    refine ⟨z,PadicInt.ext ?_⟩
    change (a : ℚ_[p]) = (((p : ℤ_[p])^n * z : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]
    exact (mul_div_cancel₀ _ nz).symm
  · rintro ⟨z,rfl⟩
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,mul_div_cancel_left₀ _ nz]
    exact z.property

theorem int_fraction (a : ℤ) (n : ℕ) :
    (a : ℚ_[p]) / p^n ∈ O ↔ (p : ℤ)^n ∣ a := by
  rw [← PadicInt.coe_intCast,integral_fraction,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_pow]

def Rep (y : Fin 2 → ℚ_[p]) (n : ℕ) (z : Fin 2 → ℤ) : Prop :=
  ∀ i, y i - (z i : ℚ_[p]) / p^n ∈ O

theorem represent (y : Fin 2 → ℚ_[p]) :
    ∃ (n : ℕ) (z : Fin 2 → ℤ), Rep y n z := by
  obtain ⟨n,a,h⟩ := Arithmetic.HamiltonSplit.OddPlace.rational_parts y
  refine ⟨n,fun i => (a i : ℤ),fun i => ?_⟩
  rw [Int.cast_natCast]
  exact h i

variable {y x : Fin 2 → ℚ_[p]} {m n : ℕ} {z w : Fin 2 → ℤ}

theorem Rep.add (h : Rep y n z) (g : Rep x n w) :
    Rep (y + x) n (z + w) := by
  intro i
  rw [Pi.add_apply,Pi.add_apply,Int.cast_add,add_div,add_sub_add_comm]
  exact (O).add_mem (h i) (g i)

theorem Rep.integral (h : Rep y n z) :
    T.combine n z = 0 ↔ ∀ i, y i ∈ O := by
  rw [T.integral_kernel]
  constructor
  · intro f i
    simpa using (O).add_mem (h i) ((int_fraction _ _).mpr (f i))
  · intro f i
    exact (int_fraction _ _).mp (by simpa using (O).sub_mem (f i) (h i))

theorem Rep.raise (h : Rep y n z) (e : n ≤ m) :
    ∃ w : Fin 2 → ℤ, Rep y m w ∧ T.combine m w = T.combine n z := by
  induction m, e using Nat.le_induction with
  | base => exact ⟨z,h,rfl⟩
  | succ m _ ih =>
    obtain ⟨w,g,t⟩ := ih
    refine ⟨fun i => p*w i,?_,(T.step_sum m w).trans t⟩
    intro i
    rw [Int.cast_mul,Int.cast_natCast,pow_succ',mul_div_mul_left _ _
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    exact g i

theorem Rep.unique_at (h : Rep y n z) (g : Rep y n w) :
    T.combine n z = T.combine n w := by
  apply (T.same n _ _).mpr
  intro i
  apply (int_fraction _ _).mp
  rw [Int.cast_sub,sub_div]
  simpa only [sub_sub_sub_cancel_left] using (O).sub_mem (g i) (h i)

end DivisionBasis
end
end ACSP.Inversion.HamiltonCurve
