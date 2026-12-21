import ACSP.UnitRatio

/-! # A solution of x² − r y² = 1 with integral trace -/
namespace ACSP.Arithmetic.Pell
open NumberField NumberField.Units
noncomputable section
variable {F : Type} [Field F] {r : F}
local notation "E" => QuadraticAlgebra F r 0

theorem embedding (σ : F →+* ℝ) (pos : 0 < σ r) :
    Nonempty (E →+* ℝ) := by
  let _ := σ.toAlgebra
  have eq : Real.sqrt (σ r) * Real.sqrt (σ r) = r • (1 : ℝ) + (0:F) • Real.sqrt (σ r) := by
    rw [Real.mul_self_sqrt pos.le,zero_smul,add_zero,Algebra.smul_def,mul_one]
    rfl
  exact ⟨(QuadraticAlgebra.lift ⟨_,eq⟩).toRingHom⟩

theorem norm {u : E} (one : u * star u = 1) :
    u.re ^ 2 - r * u.im ^ 2 = 1 := by
  have h : QuadraticAlgebra.norm u = 1 := (algebraMap F E).injective
    (by rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,one,map_one])
  simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using h

variable [Fact (∀ a : F, a^2 ≠ r + 0*a)]

theorem trace {u : E} (int : IsIntegral ℤ u) : IsIntegral ℤ (u.re + u.re) := by
  have eq : algebraMap F E (u.re + u.re) = u + star u := by ext <;> simp
  have h : IsIntegral ℤ (algebraMap F E (u.re + u.re)) := eq.symm ▸ int.add (conjugate_integral int)
  exact (isIntegral_algHom_iff (algebraMap F E).toIntAlgHom (algebraMap F E).injective).mp h

omit [Fact (∀ a : F, a^2 ≠ r + 0*a)] in
theorem off_diagonal {u : E} (one : u * star u = 1) (φ : E →+* ℝ) (large : 1 < ‖φ u‖)
    {n : ℕ} (pos : 0 < n) : (u^n).im ≠ 0 := by
  intro hz
  have st : star (u^n) = u^n := by ext <;> simp [-star_pow,hz]
  have h : u^n * u^n = 1 := by
    calc
      _ = u^n * star (u^n) := by rw [st]
      _ = 1 := by rw [star_pow,← mul_pow,one,one_pow]
  have b : 1 < ‖φ (u^n)‖ := by rw [map_pow,norm_pow]; exact one_lt_pow₀ large pos.ne'
  have big := one_lt_mul_of_lt_of_le b b.le
  rw [← norm_mul,← map_mul,h,map_one,norm_one] at big
  exact lt_irrefl _ big

variable [NumberField F]
local instance : NumberField E := NumberField.of_module_finite F E

theorem solution (σ : F →+* ℝ) (pos : 0 < σ r) :
    ∃ u : E, u * star u = 1 ∧ IsIntegral ℤ (u.re + u.re) ∧
      ∀ n : ℕ, 0 < n → (u^n).im ≠ 0 := by
  let y : E := ⟨0,1⟩
  have ny : star y ≠ y := by
    intro h
    have e : (-1:F) = 1 := congrArg QuadraticAlgebra.im h
    norm_num at e
  obtain ⟨φ⟩ := embedding σ pos
  obtain ⟨u,hi,one,large⟩ := ratio φ y ny
  exact ⟨u,one,trace hi,fun _ => off_diagonal one φ large⟩

end
end ACSP.Arithmetic.Pell
