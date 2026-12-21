import ACSP.GaloisOnFactors
import ACSP.ResidualConductor

/-! # The residual comparison for the odd division prime -/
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


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

def ResidualOnFactors (e : K₂ ≃+* ℂ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ J : Realization (G) σ e,
    Smooth σ → Admissible σ → (∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤) →
    ∀ χ : FiniteCharacter J P.scalar, (∀ u : Fˣ, χ.χ ((data F).δ u) = 1) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ v : Pl, v ≠ r.v → AwayFromTwo v → SphericalComparison N σ ρ v) ∧
        ∀ (d : Dˣ), LastUnit τ d → ∀ n : ℕ, 0 < n →
          Valued.v (C.nrd (d.val-1)) = WithZero.exp (-(n : ℤ)) → ResidualConductor r.v ρ (2+n)

variable [IsUltrametricDist D] [ProperSpace D] {e : PadicAlgCl 2 ≃+* ℂ}
    (normD : ∀ x, ‖x‖ = C.absolute x) (oddD : AwayFromTwo r.v)

include normD oddD in
theorem ResidualOnFactors.compatibility (forms : ResidualOnFactors P C e) :
    TensorCompatibility P e r := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  obtain ⟨ρ,ct,good,art⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  refine ⟨ρ,ct,fun v ne odd h sp =>
    SphericalComparison.polynomial sm ad irr ne odd h sp (good v ne odd),fun tame => ?_⟩
  by_cases move : ∃ u ∈ principalUnits D, τ u ≠ 1
  · obtain ⟨d,last⟩ := last_unit sn move
    obtain ⟨n,pos,val⟩ := last_exponent C normD last
    have le := (art d last n pos val).tame ((awayFromTwo_iff r.v).mp oddD) tame
    omega
  push Not at move
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  exact ⟨x,nx,fun d hd => by rw [move d hd]; rfl⟩

omit [IsUltrametricDist D] [ProperSpace D] in
theorem GaloisOnFactors.residual (h : GaloisOnFactors P C e) : ResidualOnFactors P C e := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  obtain ⟨ρ,ct,good,art⟩ := h σ inf J sm ad irr χ rat τ sn ir large factor
  exact ⟨ρ,ct,good,fun d last n pos val => (art d last n pos val).residual⟩

end
end ACSP.LocalGroups
