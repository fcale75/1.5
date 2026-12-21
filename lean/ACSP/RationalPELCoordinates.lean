import ACSP.PELGoodLattice
import ACSP.SplitIntegralDenominator

/-! # Rational generators of the prescribed local lattice

Choose one element of the CM field for each of the three coordinates
by simultaneous approximation. The scaled coefficients of the form
are integral at every prime above t. Clear remaining denominators
with a rational integer prime to t.
-/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {t : ℕ} [Fact t.Prime]
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℚ_[t]
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3) → ℚ_[t]
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] ℚ_[t]) → (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]))
local notation "k" => ℚ_[t]
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "N" => Fintype.card (T) = Module.finrank ℚ E

theorem approximate_scale (split : SplitAt E t) (j : Fin 3) :
    ∃ x : E, ∀ τ : T, ‖factorAt d s (τ,j) * τ x‖ = 1 := by
  let U (τ : T) := {y : (T) → k | ‖factorAt d s (τ,j) * y τ - 1‖ < 1}
  have op : IsOpen (⋂ τ, U τ) :=
    isOpen_iInter_of_finite fun τ => isOpen_lt
      ((continuous_const.mul (continuous_apply τ)).sub continuous_const).norm continuous_const
  have mem : (⋂ τ, U τ).Nonempty := by
    refine ⟨fun τ => (factorAt d s (τ,j))⁻¹,Set.mem_iInter.mpr fun τ => ?_⟩
    simp [U,factorAt_ne]
  obtain ⟨x,hx⟩ := split.dense.exists_mem_open op mem
  refine ⟨x,fun τ => ?_⟩
  have h : ‖factorAt d s (τ,j) * τ x - 1‖ < 1 := Set.mem_iInter.mp hx τ
  have near : ‖factorAt d s (τ,j) * τ x - 1‖ < ‖(1:k)‖ := by rwa [norm_one]
  exact (congrArg norm (sub_add_cancel (factorAt d s (τ,j) * τ x) 1).symm).trans
    ((IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm near.ne).trans
      ((max_eq_right near.le).trans (norm_one)))

def scaledCoefficient (j : Fin 3) (x : E) := δ * algebraMap F E (d j).val * x * star x

theorem scaledCoefficient_unit (hs : Section s) (j : Fin 3) (x : E)
    (h : ∀ τ : T, ‖factorAt d s (τ,j) * τ x‖ = 1) (τ : T) :
    ‖τ (scaledCoefficient d j x)‖ = 1 := by
  have e : τ (scaledCoefficient d j x) =
      orientation s (τ,j) * (factorAt d s (τ,j) * τ x) *
        (factorAt d s (bar τ,j) * bar τ x) := by
    rw [scaledCoefficient,map_mul,map_mul,map_mul]
    change traceWeight d (τ,j) * τ x * bar τ x = _
    rw [← factorAt_pair d s hs]
    change orientation s (τ,j) * factorAt d s (τ,j) * factorAt d s (bar τ,j) * τ x * bar τ x = _
    ring
  rw [e,norm_mul,norm_mul,h,h,mul_one,mul_one]
  unfold orientation
  split <;> simp

theorem rational_scale (hs : Section s) (split : SplitAt E t) (j : Fin 3) :
    ∃ x : E, IsIntegral ℤ (scaledCoefficient d j x) ∧
      ∀ τ : T, ‖factorAt d s (τ,j) * τ x‖ = 1 := by
  obtain ⟨x,hx⟩ := approximate_scale d s split j
  obtain ⟨m,hm,h⟩ := split.clear_denominator (scaledCoefficient d j x)
    (fun τ => (scaledCoefficient_unit d s hs j x hx τ).le)
  refine ⟨(m:E)*x,?_,fun τ => ?_⟩
  · have e : scaledCoefficient d j ((m:E)*x) = (m:E) * ((m:E) * scaledCoefficient d j x) := by
      unfold scaledCoefficient
      rw [star_mul,star_natCast]
      ring
    rw [e]
    exact (isIntegral_natCast m).mul h
  rw [map_mul,map_natCast,mul_left_comm,norm_mul,hx,Padic.norm_natCast_eq_one_iff.mpr hm,one_mul]

end
end ACSP.Picard.Sim.Geometric
