import ACSP.DivisionFourierConductor
import ACSP.UnitAverage

/-! # A well-defined conductor exponent for the local representation -/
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

/-- All matrix coefficients nonzero at the identity give the same exponent
of the reduced norm on the support of their Fourier transforms on units. -/
def FourierExponent (τ : Dˣ →* E ≃ₗ[k] E) (a : ℕ) : Prop :=
  ∀ ψ : v.adicCompletion F →+ Additive kˣ,
    PrimitiveLocal (F := F) (v := v) (k := k) ψ →
    ∀ (x : E) (l : E →ₗ[k] k), l x ≠ 0 →
      (∃ y, unitSupport (traceCharacter C ψ) τ x l y) ∧
      ∀ y, unitSupport (traceCharacter C ψ) τ x l y → y ∈ shell C a

variable [IsUltrametricDist D] [ProperSpace D]
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)

include norm irr in
theorem exponent_of_level (last : LastUnit τ d) (odd : AwayFromTwo v)
    {s : ℕ} (lev : Valued.v (C.nrd (d.val-1)) = exp (-(s : ℤ))) :
    FourierExponent C τ (2+s) := by
  intro ψ hp x l lx
  exact ⟨fourier_nonzero C norm odd hp last lx,fun _ h =>
    fourier_shell C norm odd hp last irr lev h⟩

variable [CharZero k] [IsAlgClosed k]

omit [IsUltrametricDist D] [ProperSpace D] in
theorem FourierExponent.unique [Nontrivial E] {a b : ℕ}
    (ha : FourierExponent C τ a) (hb : FourierExponent C τ b) : a = b := by
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k x).mp nx)
  obtain ⟨ψ,hp⟩ := primitive_local (F := F) (v := v) (k := k)
  obtain ⟨⟨y,hy⟩,hs⟩ := ha ψ hp x l hl
  have ea : Valued.v (C.nrd y) = exp (a : ℤ) := hs y hy
  have eb : Valued.v (C.nrd y) = exp (b : ℤ) := (hb ψ hp x l hl).2 y hy
  exact_mod_cast exp_inj.mp (ea.symm.trans eb)

include norm irr in
theorem unique_fourier_exponent [Nontrivial E] [FiniteDimensional k E]
    (odd : AwayFromTwo v) (sm : Smooth τ) (move : ∃ u ∈ principalUnits D, τ u ≠ 1) :
    (∃! a, FourierExponent C τ a) ∧ ∀ a, FourierExponent C τ a → 2 < a := by
  obtain ⟨d,last⟩ := last_unit sm move
  obtain ⟨s,pos,lev⟩ := last_exponent C norm last
  have he := exponent_of_level C norm irr last odd lev
  refine ⟨⟨_,he,fun _ h => FourierExponent.unique C h he⟩,fun a ha => ?_⟩
  rw [FourierExponent.unique C ha he]
  omega

end
end ACSP.OddDivision
