import ACSP.OddTraceLifting
import ACSP.SwanAtPrimes
import ACSP.QuaternionicHeckeTransfer

/-! # Recovering characteristic-zero traces on wild inertia at an odd place

The comparison may use a separate residual representation, identified
at almost all degree-one places by the two coefficients of its polynomial.
No comparison of integral lattices at the bad place is required. -/
namespace ACSP.LocalGroups.HeckeDataAt
open NumberField IsDedekindDomain Matrix Filter FiniteIdeles QuadraticForms
open Hecke.Wild LocalInertia Arithmetic.FiniteIsometries Hermitian OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F
variable (S : HeckeDataAt v) (e : K ≃+* ℂ)

def wildOverTwo : wild L →* GL (Fin 2) K :=
  (GeneralLinearGroup.map e.symm.toRingHom).comp S.localData.wildAction

def residualMatch (π : order (PadicAlgCl 2) →+* k) : Prop :=
  ∃ σ : Galois F →* GL (Fin 2) k, IsLocallyConstant σ ∧
    (∀ᶠ q in cofinite, AtOdd.degreeOne q →
      Reduces π (e.symm (S.a q)) (σ ((R).frob q)).val.trace ∧
      Reduces π (e.symm ((q.asIdeal.absNorm : ℂ) * (S.central q).val))
        (σ ((R).frob q)).val.det) ∧
    ∀ g : wild L, ReducesPolynomial π (S.wildOverTwo e g) (σ ((R).decomposition v g.val))

variable {S e} {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) K}

theorem atGood.wild_lift (h : S.atGood e ρ) (m : S.residualMatch e π)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) (g : wild L) :
    (S.localData.wildAction g).val.trace = e (ρ ((R).decomposition v g.val)).val.trace := by
  obtain ⟨σ,lc,good,bad⟩ := m
  have agrees : ReductionAtPrimes π ρ σ := by
    filter_upwards [S.almost,good] with q hq red
    intro deg
    obtain ⟨tr,det⟩ := h.values hq
    have hv := red deg
    rw [← tr,← det,e.symm_apply_apply,e.symm_apply_apply] at hv
    exact hv
  let δ := ((R).decomposition v).comp (wild L).subtype
  have a (x : wild L) : ReducesPolynomial π ((ρ.comp δ) x) ((σ.comp δ) x) :=
    agrees.all h.1 lc _
  have hp := below_prime v
  have ho := odd_below odd
  have un := FrobeniusPlaces.norm_natural hp (below_mem v)
  obtain ⟨n,hn,per⟩ := S.localData.formula.odd_order hp ho un g
  have p : S.wildOverTwo e g ^ n = 1 := by
    change (GeneralLinearGroup.map e.symm.toRingHom) (S.localData.wildAction g) ^ n = 1
    rw [← _root_.map_pow,show S.localData.wildAction g ^ n = 1 from per,map_one]
  have q := residual_wild_order hp ho (below_mem v) h.1
    (⟨δ g,g.val,g.property,rfl⟩ : (R).wild v)
  have lift := (odd_polynomial_lift (τ := ρ.comp δ) (σ := σ.comp δ) bad a g ⟨n,hn,p⟩ q).1
  apply e.symm.injective
  rw [e.symm_apply_apply,Matrix.trace_fin_two,map_add]
  rw [Matrix.trace_fin_two] at lift
  exact lift

theorem atGood.wild_of_residual (h : S.atGood e ρ) (m : S.residualMatch e π)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) : S.atWild e := by
  refine ⟨ρ,h.1,?_,h.wild_lift m odd⟩
  filter_upwards [S.almost] with q hq
  exact (h.values hq).1

end
end ACSP.LocalGroups.HeckeDataAt
