import ACSP.InductionSatake

/-! # One unramified principal series suffices at a spherical place -/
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



theorem spherical_root (v : Pl) : ∃ s : K₂ˣ, s.val ^ 2 = (v.asIdeal.absNorm : K₂) := by
  obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq (v.asIdeal.absNorm : K₂) (by decide : 0 < 2)
  have nz : (v.asIdeal.absNorm : K₂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  exact ⟨Units.mk0 a (fun h => nz (e.symm.trans (by rw [h,zero_pow (by decide : 2 ≠ 0)]))),e⟩

/-- One set of matrix coordinates, one tensor factor, one choice of
unramified characters and one uniformizer. -/
def SingleSpherical (N : Norms (F := F) L) (σ : L.H →* X ≃ₗ[K₂] X)
    (ρ : Galois F →* GL (Fin 2) K₂) (v : Pl) : Prop :=
  Nonempty (Standard L v (N.n v)) →
    (∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x) →
    (R).inertia v ≤ ρ.ker ∧
    ∃ (M : Standard L v (N.n v)) (s : K₂ˣ), s.val^2 = (v.asIdeal.absNorm : K₂) ∧
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module K₂ Y) (_ : Nontrivial Y)
      (τ : L.G v →* Y ≃ₗ[K₂] Y), IsTensorFactor (L.factor v) σ τ ∧
    ∃ χ ξ, UnramifiedInduction (N := N) M τ s χ ξ ∧
    ∃ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) ∧
      (ρ ((R).frob v)).val.charpoly =
        (Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
        (Polynomial.X - Polynomial.C (s.val * (ξ a).val))

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

include J in
theorem single_spherical_iff (sm : Smooth σ) (ad : Admissible σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) (ne : v ≠ p) (odd : AwayFromTwo v) :
    SingleSpherical Z.norms σ ρ v ↔ SphericalComparison Z.norms σ ρ v := by
  constructor
  · intro one M
    obtain ⟨s,sq⟩ := spherical_root v
    refine ⟨s,sq,?_⟩
    intro Y add mod nt τ _ _ _ fac line χ ξ ind
    have ns : Nontrivial (fixedSpace τ (L.K v).toSubgroup) :=
      Module.nontrivial_of_finrank_pos (by rw [line]; decide)
    obtain ⟨y,ny⟩ := exists_ne (0 : fixedSpace τ (L.K v).toSubgroup)
    obtain ⟨i,proj,left,act,_⟩ := fac.summand
    have sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x := by
      refine ⟨i y.val,fun e => ny (Subtype.ext (left.injective (e.trans (map_zero i).symm))),?_⟩
      intro g hg
      rw [act,y.property g hg]
    have std : Nonempty (Standard L v (Z.norms.n v)) := ⟨M⟩
    obtain ⟨unr,M',s',sq',Y',add',mod',nt',τ',fac',χ',ξ',ind',a',ha',eq⟩ := one std sp
    refine ⟨unr,fun a ha => ?_⟩
    have e₁ := polynomial_in_chart J sm ad irr ne odd std sp M' (ind'.polynomial fac' sq' a' ha')
    have e₂ := polynomial_in_chart J sm ad irr ne odd std sp M (ind.polynomial fac sq a ha)
    exact eq.trans (e₁.trans e₂.symm)
  intro all std sp
  obtain ⟨s,sq,matchF⟩ := all std.some
  obtain ⟨Y,nt,τ,sn,adm,ir,factor,line,χ,ξ,ind,_⟩ :=
    spherical_tensor_polynomial (N := Z.norms) sm ad irr ne odd std sp s sq
  obtain ⟨ur,eq⟩ := matchF τ sn adm ir factor line χ ξ ind
  obtain ⟨a,ha⟩ := Standard.exists_uniformizer v (F := F)
  exact ⟨ur,std.some,s,sq,Y,inferInstance,inferInstance,nt,τ,factor,χ,ξ,ind,a,ha,eq a ha⟩

end
end ACSP.LocalGroups
