import ACSP.WeilDeligneComparison
import ACSP.InertiaPlaces

/-! # From a geometric Frobenius lift to the arithmetic polynomial -/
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

def geometricLift (g : Galois K) : Prop :=
  ∀ x : Ω, ‖x‖ ≤ 1 → ‖g.symm x - x ^ v.asIdeal.absNorm‖ < 1

theorem geometricLift.inertia_mul {g : Galois K} (h : geometricLift v g)
    (ar : P.arithmetic) : g * P.lift v ∈ inertia K := by
  intro x hx
  have lt := (norm_add_le_max (P.lift v x - x ^ v.asIdeal.absNorm)
    (x ^ v.asIdeal.absNorm - g.symm x)).trans_lt
    (max_lt (ar v x hx) (by rw [norm_sub_rev]; exact h x hx))
  rw [sub_add_sub_cancel,← norm_act g,map_sub,AlgEquiv.apply_symm_apply] at lt
  exact lt

def onInertia : inertia K →* GL (Fin 2) k :=
  (ρ.comp (P.decomposition v)).comp (inertia K).subtype

def SphericalFormula (p : Polynomial ℂ) : Prop :=
  InertiaFormula e (P.onInertia v ρ) 1 0 ∧
    ∃ (g : Galois K) (s : G), geometricLift v g ∧
      FrobeniusFormula e (ρ (P.decomposition v g)) s ∧ s.val.charpoly = p

variable {P v e ρ}

theorem SphericalFormula.arithmetic {p : Polynomial ℂ}
    (h : P.SphericalFormula v e ρ p) (ar : P.arithmetic) :
    P.inertiaGroup v ≤ (dualTwo.comp ρ).ker ∧
      ((dualTwo.comp ρ) (P.frob v)).val.charpoly.map e.toRingHom = p := by
  obtain ⟨unr,g,s,geom,fr,rfl⟩ := h
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    exact MonoidHom.mem_ker.mpr ((dualTwo_one _).mpr (unr.unramified ⟨y,hy⟩))
  have kill : ρ (P.decomposition v (g * P.lift v)) = 1 :=
    unr.unramified ⟨_,geom.inertia_mul P v ar⟩
  have eq : P.decomposition v (P.lift v) = P.frob v := by
    apply AlgEquiv.ext
    intro x
    apply (P.embed v).injective
    rw [P.decomposition_action,P.action]
  rw [map_mul,eq,map_mul] at kill
  have same : ρ (P.frob v)⁻¹ = ρ (P.decomposition v g) := by
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_left kill).symm
  rw [MonoidHom.comp_apply,dualTwo_polynomial,same]
  exact fr.polynomial

end
end ACSP.FiniteIdeles.FrobeniusPlaces
