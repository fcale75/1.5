import ACSP.ReductionAtPrimes

/-! # The Swan sum at an odd prime is determined by residual Frobenius polynomials -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k] {s : ℕ}

theorem Swan.of_wild {τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k}
    (h : WildSwan (τ.comp (wild K).subtype) s) : Swan τ s := by
  obtain ⟨M,z,m,fd,gal,hz,nz,lt,mx,kill,stop,eq⟩ := h
  refine ⟨M,z,m,fd,gal,hz,nz,lt,mx,fun g hg => kill ⟨g,hg⟩,stop,restrictions_pos M,eq.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  have e : fixedColumns τ (lowerWild M z i) =
      wildFixed (τ.comp (wild K).subtype) (lowerWild M z i) := by
    ext x
    exact ⟨fun a g hg => a g.val hg,fun a g hg => a ⟨g,hg.1⟩ hg⟩
  rw [e]

end
end ACSP.LocalInertia

namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Matrix QuadraticForms LocalInertia
open Hecke Hecke.Wild OddDivision Arithmetic.FiniteIsometries Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)} {s : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F
variable {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {σ : Galois F →* GL (Fin 2) k}

theorem odd_below (odd : (2 : 𝓞 F) ∉ v.asIdeal) : Odd (below v) :=
  (below_prime v).odd_of_ne_two (by
    intro eq
    have h := below_mem v
    rw [eq,Nat.cast_ofNat] at h
    exact odd h)

theorem ReductionAtPrimes.swan_iff (h : ReductionAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    Swan (ρ.comp ((R).decomposition v)) s ↔ Swan (σ.comp ((R).decomposition v)) s := by
  have hp := below_prime v
  have ho := odd_below odd
  have un := FrobeniusPlaces.norm_natural hp (below_mem v)
  let δ := ((R).decomposition v).comp (wild L).subtype
  have act (g : wild L) : ReducesPolynomial π ((ρ.comp δ) g) ((σ.comp δ) g) :=
    h.all ct lc _
  constructor
  · intro a
    apply Swan.of_wild
    refine WildSwan.reduce hp ho un act ?_ a.restrict_wild
    intro g
    have near : ∀ᶠ x in 𝓝 (1 : Gal(AlgebraicClosure L/L)), σ ((R).decomposition v x) = 1 := by
      have e := (lc.comp_continuous ((R).decomposition_continuous v)).eventually_eq 1
      simpa using e
    obtain ⟨j,hj⟩ := wild_power g.property hp un _ near
    refine ⟨below v ^ j,ho.pow,?_⟩
    rw [← _root_.map_pow]
    exact hj
  intro b
  apply Swan.of_wild
  refine WildSwan.lift hp ho un act ?_ b.restrict_wild
  intro g
  exact residual_wild_order hp ho (below_mem v) ct ⟨δ g,⟨g.val,g.property,rfl⟩⟩

end
end ACSP.FiniteIdeles
