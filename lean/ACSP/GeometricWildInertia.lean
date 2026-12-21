import ACSP.GeometricWeilFrobenius
import ACSP.DualWildBreak
import ACSP.LocalWeilWild

/-! # Inertial compatibility after reversing the Frobenius convention -/
namespace ACSP.FiniteIdeles.FrobeniusPlaces
open NumberField IsDedekindDomain LocalInertia Matrix IsUltrametricDist
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra
variable {F k : Type} [Field F] [NumberField F] [Field k] (P : FrobeniusPlaces F)
    (v : HeightOneSpectrum (𝓞 F)) (e : k ≃+* ℂ) (ρ : Galois F →* GL (Fin 2) k)
local notation "K" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
local notation "G" => GL (Fin 2) ℂ

def DivisionFormula (φ : wild K →* G) : Prop :=
  ∃ (τ : inertia K →* G) (N : Matrix (Fin 2) (Fin 2) ℂ),
    InertiaFormula e (P.onInertia v ρ) τ N ∧
      τ.comp (Subgroup.inclusion wild_inertia) = φ

variable {P v e ρ}

theorem DivisionFormula.dual_trace {φ : wild K →* G}
    (h : P.DivisionFormula v e ρ φ) (w : wild K) :
    (dualTwo (φ w)).val.trace = e (dualTwo (ρ (P.decomposition v w.val))).val.trace := by
  obtain ⟨τ,N,h,rfl⟩ := h
  rw [dualTwo_trace,dualTwo_trace,← map_inv]
  exact h.trace (Subgroup.inclusion wild_inertia w⁻¹)

end
end ACSP.FiniteIdeles.FrobeniusPlaces
