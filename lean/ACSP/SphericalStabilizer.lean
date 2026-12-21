import ACSP.SphericalExistence
import ACSP.SphericalPolynomial
import ACSP.AdelicBox

/-! # A compact open stabilizer with prescribed full local factor -/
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

omit [NumberField F] in
theorem spherical_level (sm : Smooth σ) {x : X}
    (fix : ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x) :
    ∃ V : OpenSubgroup L.H, IsCompact (V : Set L.H) ∧
      L.Full V v ∧ x ∈ fixedSpace σ V.toSubgroup := by
  let B : L.Box := ⟨L.K,fun w => isCompact_iff_compactSpace.mpr (L.compact w),
    Eventually.of_forall (fun _ => rfl)⟩
  let _ : MulAction L.H X := MulAction.compHom X σ
  let H : OpenSubgroup L.H := ⟨MulAction.stabilizer L.H x,(sm x).isOpen_fiber x⟩
  let V := B.level ⊓ H
  refine ⟨V,B.level_compact.of_isClosed_subset V.isClosed (fun _ h => h.1),
    ⟨fun _ h => h.1 v,?_⟩,fun _ h => h.2⟩
  intro g hg
  refine ⟨?_,fix g hg⟩
  intro w
  change (L.factor w).proj ((L.factor v).incl g) ∈ L.K w
  by_cases e : w = v
  · subst w
    rwa [(L.factor v).left]
  rw [L.disjoint e]
  exact (L.K w).one_mem

/-- Characterization in terms of the upper triangular subgroup alone. -/
def IsSatakePolynomial (M : Standard L v (N.n v)) (σ : L.H →* X ≃ₗ[K₂] X)
    (f : Polynomial K₂) : Prop :=
  ∃ T : BorelTest (Norms.embedGL (N := N) M) σ,
    let a := (Standard.exists_uniformizer v (F := F)).choose
    f = (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : K₂) * (T.α a).val)) *
      (Polynomial.X - Polynomial.C (T.β a).val)

theorem unique_satake (sm : Smooth σ) (ad : Admissible σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x) :
    ∃! f, IsSatakePolynomial (N := N) h.some σ f := by
  obtain ⟨x,nx,fix⟩ := sp
  obtain ⟨V,cv,full,hx⟩ := spherical_level sm fix
  let q : N.primes V p p := ⟨v,h,odd,ne,ne,full⟩
  obtain ⟨T⟩ := Norms.borel_at_good sm ad irr cv q ⟨x,hx,nx⟩
  refine ⟨_,⟨T,rfl⟩,?_⟩
  rintro f ⟨U,eq⟩
  exact eq.trans (good_polynomial cv q irr hx nx U T)

end
end ACSP.LocalGroups
