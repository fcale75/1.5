import ACSP.TensorSatakePolynomial
import ACSP.TensorParameterTrace

/-! # Galois attachment formulated in terms of actual local factors

At spherical places use normalized unramified induction. At the
division place use the last principal unit level and Artin conductor.
-/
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


def SphericalComparison (N : Norms (F := F) L) (σ : L.H →* X ≃ₗ[K₂] X)
    (ρ : Galois F →* GL (Fin 2) K₂) (v : Pl) : Prop :=
  ∀ M : Standard L v (N.n v), ∃ s : K₂ˣ, s.val ^ 2 = (v.asIdeal.absNorm : K₂) ∧
    ∀ {Y : Type} [AddCommGroup Y] [Module K₂ Y] [Nontrivial Y] (τ : L.G v →* Y ≃ₗ[K₂] Y),
      Smooth τ → Admissible τ → (∀ T, Stable τ T → T ≠ ⊥ → T = ⊤) →
      IsTensorFactor (L.factor v) σ τ → Module.finrank K₂ (fixedSpace τ (L.K v).toSubgroup) = 1 →
      ∀ χ ξ, UnramifiedInduction (N := N) M τ s χ ξ →
        (R).inertia v ≤ ρ.ker ∧ ∀ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) →
          (ρ ((R).frob v)).val.charpoly =
            (Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
            (Polynomial.X - Polynomial.C (s.val * (ξ a).val))

variable (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)


theorem SphericalComparison.polynomial (localEq : SphericalComparison N σ ρ v) :
    (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly =
      satakePolynomial (N := N) sm ad irr ne odd h sp := by
  obtain ⟨s,sq,cmp⟩ := localEq h.some
  obtain ⟨W,nt,τ,sn,adm,ir,factor,line,χ,ξ,ind,eq⟩ :=
    spherical_tensor_polynomial (N := N) sm ad irr ne odd h sp s sq
  obtain ⟨unr,good⟩ := cmp τ sn adm ir factor line χ ξ ind
  obtain ⟨a,ha⟩ := Standard.exists_uniformizer v (F := F)
  exact ⟨unr,(good a ha).trans (eq a ha).symm⟩

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

def GaloisOnFactors (e : K₂ ≃+* ℂ) : Prop :=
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
          Valued.v (C.nrd (d.val-1)) = WithZero.exp (-(n : ℤ)) → ArtinAt r.v ρ (2+n)

variable [IsUltrametricDist D] [ProperSpace D] {e : PadicAlgCl 2 ≃+* ℂ}
    (normD : ∀ x, ‖x‖ = C.absolute x) (oddD : AwayFromTwo r.v)

include normD oddD in
theorem GaloisOnFactors.trace (forms : GaloisOnFactors P C e) : TensorTrace P C e := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  obtain ⟨ρ,ct,good,art⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  refine ⟨ρ,ct,fun v ne odd h sp =>
    SphericalComparison.polynomial sm ad irr ne odd h sp (good v ne odd),?_⟩
  have move : ∃ u ∈ principalUnits D, τ u ≠ 1 := by
    by_contra! no
    obtain ⟨x,nx⟩ := exists_ne (0 : E)
    exact no_principal_fixed C normD ir large N x nx (fun d hd _ => by rw [no d hd]; rfl)
  obtain ⟨d,last⟩ := last_unit sn move
  obtain ⟨n,pos,val⟩ := last_exponent C normD last
  apply ParameterTrace.of_artin C normD oddD sn ir move
  intro a ha
  rw [FourierExponent.unique C ha (exponent_of_level C normD ir last oddD val)]
  exact art d last n pos val

end
end ACSP.LocalGroups
