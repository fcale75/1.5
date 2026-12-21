import ACSP.QuadraticSubfield
import ACSP.AuxiliaryPrime

/-!
# Choosing the prime from the quaternion algebra

Use the first generator to choose the quadratic subfield before
choosing the prime. Each rational embedding of the ground field
then admits a local square root of the first parameter.
-/
namespace ACSP.Hermitian.QuaternionModel
open Auxiliary OddDivision

variable {F D : Type*} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D)

theorem root_at {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
    [NumberField (QuadraticAlgebra F a 0)]
    {t : ℕ} [Fact t.Prime] (s : SplitAt (QuadraticAlgebra F a 0) t)
    (σ : F →ₐ[ℚ] ℚ_[t]) :
    ∃ r : ℚ_[t], r^2 = σ a := by
  let _ : Algebra F ℚ_[t] := σ.toRingHom.toAlgebra
  have h := s.relative_count (F := F)
  rw [QuadraticAlgebra.finrank_eq_two] at h
  obtain ⟨ρ⟩ : Nonempty (QuadraticAlgebra F a 0 →ₐ[F] ℚ_[t]) :=
    Fintype.card_pos_iff.mp (by rw [h]; decide)
  refine ⟨ρ QuadraticAlgebra.omega,?_⟩
  rw [sq,← map_mul,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,
    map_zero,zero_mul,add_zero,AlgHom.commutes]
  rfl

theorem adapted_prime (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ 3 < t ∧ ℓ ≠ t ∧ SplitAt F t ∧
      Nonempty (Parameters (AlgebraicClosure (ZMod ℓ)) t) ∧
      ∀ σ : F →ₐ[ℚ] ℚ_[t], ∃ r : ℚ_[t], r^2 = σ B.a ∧ r ≠ 0 ∧ σ B.b ≠ 0 := by
  let _ := B.field_condition
  let K := QuadraticAlgebra F B.a 0
  let _ : NumberField K := NumberField.of_module_finite F K
  obtain ⟨t,hp,gt,large,ne,s,d⟩ := auxiliary K ℓ n
  refine ⟨t,hp,gt,large,ne,s.subfield (IsScalarTower.toAlgHom ℚ F K),d,fun σ => ?_⟩
  obtain ⟨r,h⟩ := root_at s σ
  refine ⟨r,h,?_,((map_ne_zero σ).mpr B.second_ne)⟩
  rintro rfl
  exact ((map_ne_zero σ).mpr B.first_ne)
    (h.symm.trans (by norm_num))

end ACSP.Hermitian.QuaternionModel
