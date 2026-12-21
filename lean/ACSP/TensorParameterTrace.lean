import ACSP.DivisionParameterTrace

/-! # The local comparison on the tensor factor of a complex automorphic representation -/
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


def TensorAt (e : K₂ ≃+* ℂ) (r : L.Place Dˣ)
    (condition : ∀ {E : Type} [AddCommGroup E] [Module K₂ E],
      (Dˣ →* E ≃ₗ[K₂] E) → (Galois F →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ J : Realization (G) σ e,
    ∀ (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤),
    ∀ χ : FiniteCharacter J P.scalar, (∀ u : Fˣ, χ.χ ((data F).δ u) = 1) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (v : Pl) (ne : v ≠ r.v) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
          (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x),
          (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly =
            satakePolynomial (N := N) sm ad irr ne odd h sp) ∧
        condition τ ρ


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

def TensorTrace (e : K₂ ≃+* ℂ) : Prop :=
  TensorAt P e r (fun τ ρ => ParameterTrace C τ ρ)

def TensorArtin (e : K₂ ≃+* ℂ) : Prop :=
  TensorAt P e r (fun τ ρ => ∀ a, FourierExponent C τ a → ArtinAt r.v ρ a)

variable [IsUltrametricDist D] [ProperSpace D] {e : PadicAlgCl 2 ≃+* ℂ}
    (normD : ∀ x, ‖x‖ = C.absolute x) (odd : AwayFromTwo r.v)

include normD odd in
theorem TensorTrace.compatibility (forms : TensorTrace P C e) : TensorCompatibility P e r := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  obtain ⟨ρ,ct,good,h⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  refine ⟨ρ,ct,good,fun tame => ?_⟩
  by_cases move : ∃ u ∈ principalUnits D, τ u ≠ 1
  · obtain ⟨g,hg,ne⟩ := ParameterTrace.detect C normD odd sn ir move h
    exfalso
    apply ne
    rw [MonoidHom.mem_ker.mp (tame hg),Units.val_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
  push Not at move
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  exact ⟨x,nx,fun d hd => by rw [move d hd]; rfl⟩

include normD odd in
theorem TensorArtin.trace (forms : TensorArtin P C e) : TensorTrace P C e := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  obtain ⟨ρ,ct,good,h⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  have move : ∃ u ∈ principalUnits D, τ u ≠ 1 := by
    by_contra! no
    obtain ⟨x,nx⟩ := exists_ne (0 : E)
    exact no_principal_fixed C normD ir large N x nx (fun d hd _ => by rw [no d hd]; rfl)
  exact ⟨ρ,ct,good,ParameterTrace.of_artin C normD odd sn ir move h⟩

end
end ACSP.LocalGroups
