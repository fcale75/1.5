import ACSP.SphericalFrobenius

/-! # The good prime hypothesis for Theorem B using only local representations -/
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


/-- The comparison at good primes involves no global level or sums of translates. -/
def CuspidalSatake (r : L.Place Dˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) → Smooth σ → Admissible σ →
    (∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤) →
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ v : Pl, v ≠ r.v → AwayFromTwo v → ∀ h : Nonempty (Standard L v (N.n v)),
          (∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x) →
          (R).inertia v ≤ ρ.ker ∧ SatakeAt (N := N) h.some σ ρ) ∧
        ¬ (R).wild r.v ≤ ρ.ker

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

theorem CuspidalSatake.wild (forms : CuspidalSatake J.points r) :
    CuspidalWild J.points r := by
  intro X add mod σ inf occurs sm ad irr char E addE modE finE τ sn simple large span
  obtain ⟨ρ,ct,good,wild⟩ := forms σ inf occurs sm ad irr char τ sn simple large span
  have d (V : OpenSubgroup L.H) (q : Z.norms.primes V r.v r.v)
      (x : X) (hx : x ∈ fixedSpace σ V.toSubgroup) (nx : x ≠ 0) :
      (R).inertia q.val ≤ ρ.ker ∧ SatakeAt (N := Z.norms) q.property.split.some σ ρ :=
    good q.val q.property.first q.property.odd q.property.split
      ⟨x,nx,fun g hg => hx _ (q.property.full.incl g hg)⟩
  refine ⟨ρ,ct,?_,?_,wild⟩
  · rintro V cv q ⟨x,hx,nx⟩
    obtain ⟨ur,s⟩ := d V q x hx nx
    exact ⟨ur,fun y hy => (SatakeAt.operators J cv q irr s hy).1⟩
  intro V cv q y hy
  by_cases e : y = 0
  · rw [e,map_zero,smul_zero]
  exact (SatakeAt.operators J cv q irr (d V q y hy e).2 hy).2

end
end ACSP.LocalGroups
