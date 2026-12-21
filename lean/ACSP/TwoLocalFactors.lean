import ACSP.CuspidalConductor
import ACSP.DivisionLocalFactor

/-! # Two values of the local factor suffice in Theorem B -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero




def residueSize (v : Pl) : K₂ˣ :=
  Units.mk0 (v.asIdeal.absNorm : K₂) (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))

/-- Compare the ratio of the factors at two unramified twists. -/
def FactorComparison (v : Pl) [StarRing D] [alg : Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {E : Type} [AddCommGroup E] [Module K₂ E]
    (τ : Dˣ →* E ≃ₗ[K₂] E) (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∃ (ψ : v.adicCompletion F →+ Additive K₂ˣ) (a : ℕ) (γ : K₂ˣ),
    PrimitiveLocal (F := F) (v := v) (k := K₂) ψ ∧ ArtinAt v ρ a ∧
    LocalEquation C ψ τ (residueSize v) 1 γ ∧
    LocalEquation C ψ τ (residueSize v) (Units.mk0 2 two_ne_zero)
      (γ * (Units.mk0 2 two_ne_zero)^a)

def CuspidalFactors (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) →
    ∀ (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤),
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (v : Pl) (ne : v ≠ r.v) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
          (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x),
          (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly =
            satakePolynomial (N := N) sm ad irr ne odd h sp) ∧
        FactorComparison r.v C τ ρ


variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)
    {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
    {τ : Dˣ →* E ≃ₗ[K₂] E}

theorem factor_comparison_iff (norm : ∀ x, ‖x‖ = C.absolute x)
    (odd : AwayFromTwo r.v) (sm : Smooth τ)
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) [Nontrivial E]
    (move : ∃ u ∈ principalUnits D, τ u ≠ 1) (ρ : Galois F →* GL (Fin 2) K₂) :
    FactorComparison r.v C τ ρ ↔ (∀ a, FourierExponent C τ a → ArtinAt r.v ρ a) := by
  obtain ⟨d,last⟩ := last_unit sm move
  let two : K₂ˣ := Units.mk0 2 two_ne_zero
  constructor
  · rintro ⟨ψ,a,γ,hp,art,one,second⟩ b hb
    obtain ⟨c,h⟩ := hb.factor C norm irr odd hp last (residueSize r.v)
    have eq : γ = c := by
      simpa using LocalEquation.unique C norm odd hp last one (h 1)
    subst γ
    have powers : two^a = two^b :=
      mul_left_cancel (LocalEquation.unique C norm odd hp last second (h two))
    have raw := congrArg Units.val powers
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at raw
    change (2 : K₂)^a = 2^b at raw
    have nat : (2 : ℕ)^a = 2^b := by exact_mod_cast raw
    exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) nat) ▸ art
  intro compat
  obtain ⟨ψ,hp⟩ := primitive_local (v := r.v) (F := F) (k := K₂)
  obtain ⟨⟨a,ha,_⟩,_⟩ := unique_fourier_exponent C norm irr odd sm move
  obtain ⟨c,hc⟩ := ha.factor C norm irr odd hp last (residueSize r.v)
  exact ⟨ψ,a,c,hp,compat _ ha,by simpa using hc 1,hc two⟩

theorem cuspidal_factors_iff (norm : ∀ x, ‖x‖ = C.absolute x)
    (odd : AwayFromTwo r.v) :
    CuspidalFactors P r C ↔ CuspidalConductor P r C := by
  constructor
  all_goals
    intro forms X add mod σ inf occurs sm ad irr char Y addY modY finY π sn simple large span
    obtain ⟨ρ,ct,good,test⟩ := forms σ inf occurs sm ad irr char π sn simple large span
    have : Nontrivial Y := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
    have move : ∃ u ∈ principalUnits D, π u ≠ 1 := by
      by_contra! no
      obtain ⟨x,nx⟩ := exists_ne (0 : Y)
      exact no_principal_fixed C norm simple large N x nx (fun d hd _ => by rw [no d hd]; rfl)
    have e := factor_comparison_iff (r := r) C norm odd sn simple move ρ
    refine ⟨ρ,ct,good,?_⟩
    first | exact e.mp test | exact e.mpr test

end
end ACSP.LocalGroups
