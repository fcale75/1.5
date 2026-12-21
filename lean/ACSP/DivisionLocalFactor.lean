import ACSP.LocalFactorUnique

/-! # Identification of the conductor with the exponent in the local functional equation -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet Picard
open WithZero FiniteIdeles IsLocalRing
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

open Weil
variable {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {x : E} {l : E →ₗ[k] k} {d : Dˣ}
    (norm : ∀ u, ‖u‖ = C.absolute u)

variable {ψ : v.adicCompletion F →+ Additive kˣ} {a : ℕ} {δ : ℝ}
local notation "Ψ" => traceCharacter C ψ

open Filter
variable {c q w : kˣ}

/-- The constant accommodates the choice of measure and the shift
in the zeta variable. The dependence on the unramified twist is exact. -/
def FactorExponent (ψ : v.adicCompletion F →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (q : kˣ) (a : ℕ) : Prop :=
  ∃ α : kˣ, ∀ w : kˣ, LocalEquation C ψ τ q w (α*w^a)

variable [IsUltrametricDist D] [ProperSpace D] [CharZero k] [IsAlgClosed k]
    [Nontrivial E] [FiniteDimensional k E]
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (odd : AwayFromTwo v) (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ)
    (last : LastUnit τ d)

include norm odd hp last in
omit [FiniteDimensional k E] [IsAlgClosed k] in
theorem FactorExponent.unique {b : ℕ} (ha : FactorExponent C ψ τ q a)
    (hb : FactorExponent C ψ τ q b) : a = b := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨β,hβ⟩ := hb
  exact exponent_unique (α := α) (β := β) (fun w =>
    LocalEquation.unique C norm odd hp last (hα w) (hβ w))

include norm irr odd hp last in
theorem FourierExponent.factor (h : FourierExponent C τ a) (q : kˣ) :
    FactorExponent C ψ τ q a := by
  obtain ⟨c,law⟩ := gauss_law C norm irr odd hp last h
  obtain ⟨_,z,hz,_⟩ := supported_scalar C irr hp h
  refine ⟨c * (q^2)^a,fun w => ?_⟩
  rw [mul_assoc,← mul_pow]
  exact law.equation C norm ⟨z,hz⟩ q w

include norm irr odd hp in
theorem factor_exponent_iff (sm : Smooth τ)
    (move : ∃ u ∈ principalUnits D, τ u ≠ 1) :
    FactorExponent C ψ τ q a ↔ FourierExponent C τ a := by
  obtain ⟨d,last⟩ := last_unit sm move
  constructor
  · intro h
    obtain ⟨⟨b,hb,_⟩,_⟩ := unique_fourier_exponent C norm irr odd sm move
    have e := FactorExponent.unique C norm odd hp last h
      (hb.factor C norm irr odd hp last q)
    exact e.symm ▸ hb
  intro h
  exact h.factor C norm irr odd hp last q

end
end ACSP.OddDivision
