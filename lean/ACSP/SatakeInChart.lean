import ACSP.TraceInChart
import ACSP.SatakeUniformizer

/-! # The polynomial from any splitting and any Borel functional -/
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

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

include J in
theorem polynomial_in_chart
    (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (Z.norms.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)
    (M : Standard L v (Z.norms.n v)) {f : Polynomial K₂}
    (hf : IsSatakePolynomial (N := Z.norms) M σ f) :
    f = satakePolynomial (N := Z.norms) sm ad irr ne odd h sp := by
  have hs : IsSatakePolynomial (N := Z.norms) h.some σ
      (satakePolynomial (N := Z.norms) sm ad irr ne odd h sp) :=
    (unique_satake (N := Z.norms) sm ad irr ne odd h sp).exists.choose_spec
  obtain ⟨T,t⟩ := hf
  obtain ⟨U,u⟩ := hs
  refine t.trans (Eq.trans ?_ u.symm)
  obtain ⟨x,nx,fix⟩ := sp
  obtain ⟨V,cv,full,hx⟩ := spherical_level sm fix
  let q : Z.norms.primes V p p := ⟨v,h,odd,ne,ne,full⟩
  let a := (Standard.exists_uniformizer v (F := F)).choose
  have tr := smul_left_injective K₂ nx ((Norms.trace_in_chart cv q M T irr hx).symm.trans
    (Norms.trace_at_good cv q U irr hx))
  have scalar (S : Standard L v (Z.norms.n v))
      (R₁ : BorelTest (Norms.embedGL (N := Z.norms) S) σ) :
      σ ((L.factor v).incl (J.scalar v a)) x = ((R₁.α a).val * (R₁.β a).val) • x := by
    rw [← J.standard_scalar S]
    refine scalar_formula (Norms.embedGL (N := Z.norms) S) R₁ irr a ?_ x
    intro g
    apply central_factor (L.factor v)
    intro y
    obtain ⟨w,rfl⟩ := S.chart.surjective y
    exact (central_scalar a w).map S.chart
  have prod := smul_left_injective K₂ nx ((scalar M T).symm.trans (scalar h.some U))
  have form (a b : K₂) :
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
        Polynomial.X^2 - Polynomial.C (a+b)*Polynomial.X + Polynomial.C (a*b) := by
    rw [map_add,map_mul]
    ring
  dsimp only [q] at tr
  rw [form,form,tr,mul_assoc _ (T.α a).val (T.β a).val,
    mul_assoc _ (U.α a).val (U.β a).val,prod]

include J in
theorem satake_some_chart
    (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (Z.norms.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)
    (ρ : Galois F →* GL (Fin 2) K₂) :
    (∃ M : Standard L v (Z.norms.n v), SatakeAt (N := Z.norms) M σ ρ) ↔
      (ρ ((R).frob v)).val.charpoly = satakePolynomial (N := Z.norms) sm ad irr ne odd h sp := by
  constructor
  · rintro ⟨M,hM⟩
    exact polynomial_in_chart J sm ad irr ne odd h sp M hM
  intro eq
  exact ⟨h.some,(satake_iff (N := Z.norms) sm ad irr ne odd h sp ρ).mpr eq⟩

end
end ACSP.LocalGroups
