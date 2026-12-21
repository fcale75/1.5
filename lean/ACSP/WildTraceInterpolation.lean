import ACSP.SphericalTraceTests

/-! # Finite precision at the spherical places, one 2-adic representation at the division place -/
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
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable (φ : WildParameter r.v D) (e : K₂ ≃+* ℂ)

def SphericalTests (p : Pl) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
      TracePrecision.Tests Z.norms p σ e

theorem GlobalSatake.tests (p : Pl) (h : GlobalSatake J e p) : SphericalTests J e p := by
  intro W c σ ad χ sm fc rat sc
  obtain ⟨ρ,good⟩ := h W c ad χ sm fc rat sc
  exact TracePrecision.tests good

theorem WildTraceComparison.spherical [ProperSpace D] [IsUltrametricDist D]
    (wild : WildTraceComparison (r := r) J φ e) (test : SphericalTests J e r.v) :
    GlobalSatake J e r.v := by
  intro W c σ ad χ sm fc rat sc
  have : Nontrivial W := nontrivial_constituent c
  obtain ⟨x,nx⟩ := exists_ne (0 : W)
  obtain ⟨E,nt,τ,sn,adm,ir,_,fac⟩ := r.exists_factor _
    (smooth_constituent c) ad (restrict_simple c.stable c.simple) nx
  have : FiniteDimensional ℂ E := division_finite sn adm ir
  obtain ⟨ρ,tr,_⟩ := wild W c ad χ sm fc rat sc (E := ↥E) τ sn ir fac
  exact TracePrecision.attach J (smooth_constituent c) ad (restrict_simple c.stable c.simple)
    tr (test W c ad χ sm fc rat sc)

end
end ACSP.LocalGroups
