import ACSP.RationalNormalSubgroup

/-! # The remaining ordinary vanishing input for the polarized unitary surfaces -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL

def PELVanishing : Prop :=
  ∀ ha : ∀ ν : F →+* ℝ, ν a < 0, IsCMField E →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (d : Fin 3 → Fˣ), σ (d 0).val < 0 →
    (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    1 < Module.finrank ℂ (Variations d (Module.finBasis ℚ F)) →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.LocalIdentification d τ →
    ∀ (φ : E →+* ℂ), extendsReal φ σ →
    ∀ (R : GL (Fin 3) ℂ) (basis : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d)),
      (Sim.Away.full t (diagonalForm a d)).vanishing
        (AlgebraicClosure (ZMod ℓ)) τ (domainAt φ (conjugate_quadratic ha φ) basis)

variable {a σ}


set_option maxHeartbeats 1000000 in
theorem PELVanishing.surface (van : PELVanishing a σ) : SurfaceVanishing a σ := by
  intro ha cm ℓ hl
  obtain ⟨b,h⟩ := van ha cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st d neg pos other τ ex
  have dim := variations_dimension d (Module.finBasis ℚ F) σ neg pos other
  have st' : SplitAt F t := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  exact h t gt large ne st d neg pos other (diagonal_polarized ha d σ)
    (Sim.Geometric.reduced_simple d a) (Sim.Geometric.simple_geometric d a) (by rw [dim]; decide)
    τ ex (EmbeddingPrime.quadratic st' τ ex) (Sim.Geometric.local_identification d st τ ex)

end
end ACSP.Picard
