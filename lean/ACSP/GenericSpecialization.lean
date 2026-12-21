import ACSP.JacquetSpecialization
import ACSP.GenericJacquet
import ACSP.TorusEscape

/-! # Integral specialization with exceptional characters omitted -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I K k R Z Z₀ : Type} [Fintype I] [Field K] [Field k]
    [CommRing R] [CommRing Z] [CommRing Z₀]
    (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
    (D : SmoothCenter (GroupAt ℚ_[t] I) K Z₀)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I
local notation "U" => upper ℚ_[t] I
local notation "J" => fullLevel t I

variable [IsAlgClosed K] [CharZero K]

theorem jacquet_of_regular_lift (ι : R →+* K) (inj : Function.Injective ι) (red : R →+* k)
    (z : Z) (u : Z₀) (a : Fin 3 → T) (lift : LiftedCoefficients C D ι red z u)
    (s : Finset ((T) × K)) (large : ∀ p ∈ s, ∃ i j, 1 < ‖(p.1.2 i j).val‖)
    (induction_law : ∀ χ : (T) →* Kˣ, IsLocallyConstant χ →
      (∀ p ∈ s, (χ p.1).val ≠ p.2) → ∀ v : Principal.space (U) diag χ,
      D.act (Principal.series (U) diag χ) (Principal.smooth _ _ _) u v =
        (∑ j, (χ (a j)).val) • v) :
    JacquetTest C z (fun j => diag (a j)) := by
  rw [jacquet_test_iff]
  apply lift.mono
  rintro n ⟨b,hb,hk⟩
  rw [← hk]
  apply orbit_sum_reduction ι inj red _ b
  rw [hb]
  have : CompactSpace (J n) := full_compact n
  apply jacquet_formula_avoiding (U) (J n) diag diag_cont normalizes (full_open n) s
    (fun p hp => infinite_orbit (J n) p.1 (large p hp)) _ a
  intro χ lc avoid v fix
  rw [central_value_at_one (U) (J n) diag D (full_open n) u χ v fix,induction_law χ lc avoid]
  rfl

end
end ACSP.Picard.Sim.Ball
