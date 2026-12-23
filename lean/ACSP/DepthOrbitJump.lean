import ACSP.DepthContribution

/-! # A lower bound on growth from the second to the third level -/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (avg : Average (v.adicCompletionIntegers F).toSubring π ρ)
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)

include p in
omit [CharP k 2] in
theorem fixed_le (j : ℕ) :
    fixedSpace (R).toSubring (π.val^j) ρ ≤ fixedSpace (R).toSubring (π.val^(j+1)) ρ := by
  intro x hx g hg
  apply hx g
  intro a b
  obtain ⟨z,hz,e⟩ := hg a b
  exact ⟨π.val*z,Subring.mul_mem _ (generator_mem v p) hz,by rw [e,pow_succ,mul_assoc]⟩

include p fin in
omit [CharP k 2] in
theorem heights_le (L : Submodule k V) :
    heights v ρ L π 2 ≤ heights v ρ L π 3 := by
  have := fin 3 (by decide)
  have : FiniteDimensional k (L ⊓ fixedSpace (R).toSubring (π.val^3) ρ : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  exact Submodule.finrank_mono (inf_le_inf_left L (fixed_le v p ρ 2))

include p avg fin vis in
theorem orbit_jump {x : V} (nz : x ≠ 0) (cancel : Cancels ρ x)
    (first : x ∈ fixedSpace (R).toSubring (π.val^1) ρ) :
    heights v ρ (orbit ρ x) π 2 + jump (Q₀) ≤ heights v ρ (orbit ρ x) π 3 := by
  obtain ⟨L,_,h⟩ := orbit_quotient v A i p ρ avg fin vis nz cancel first
  have mono := heights_le v p ρ fin L
  rw [h 2 (by decide),h 3 (by decide)]
  norm_num [weight,width,jump]
  have bound : (Q₀) ≤ (Q₀)^3 := Nat.le_self_pow (by decide) _
  omega

end
end ACSP.Sp.Parameter.Depth
