import ACSP.SplitSpectralRestriction
import ACSP.OddPELSpectral

/-! # Split spectral restrictions supply the centres in Theorem B -/
namespace ACSP.Picard
noncomputable section

def PELRestriction (F : Type) [Field F] [NumberField F] :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) [Fact t.Prime], 3 < t → ℓ ≠ t →
    Sim.SplitRestriction t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ))

def PELRestriction.spectrum {F : Type} [Field F] [NumberField F]
    (P : PELRestriction F) : PELSpectrum F :=
  fun ℓ _ t _ large ne => (P ℓ t large ne).parabolic
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne)

end
end ACSP.Picard
