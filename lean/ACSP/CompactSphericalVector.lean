import ACSP.RealizedSatakeOperators

/-! # Spherical vectors for a different compact subgroup in the same factor

Conjugate the compact subgroup into the integral matrices by a stable
lattice, then translate the vector by that change of basis. -/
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

variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])

theorem Split.translate_integral {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (τ : L.H →* X ≃ₗ[k] X) (x : X) (nx : x ≠ 0)
    (fix : ∀ g, integralGL (PadicInt.subring t) g → τ (s.factor.incl g) x = x) :
    ∃ y : X, y ≠ 0 ∧ ∀ g ∈ L.K s.v, τ ((L.factor s.v).incl g) y = y := by
  let V := (L.K s.v).toSubgroup
  let _ : CompactSpace V := L.compact s.v
  let ρ := s.chart.symm.toMulEquiv.toMonoidHom.comp V.subtype
  have ct : Continuous ρ := s.chart.symm.continuous.comp continuous_subtype_val
  obtain ⟨b,hb⟩ := bounded_conjugate ρ fun i j =>
    (Units.continuous_val.comp ct).matrix_elem i j
  have ok (g : V) : integralGL (PadicInt.subring t) (b⁻¹ * ρ g * b) := by
    refine ⟨hb g,?_⟩
    rw [Units.inv_eq_val_inv,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,← map_inv]
    exact hb g⁻¹
  refine ⟨τ (s.factor.incl b) x,(map_ne_zero_iff _ (τ _).injective).mpr nx,?_⟩
  intro g hg
  have e : (L.factor s.v).incl g * s.factor.incl b =
      s.factor.incl b * s.factor.incl (b⁻¹ * ρ ⟨g,hg⟩ * b) := by
    rw [← map_mul,← mul_assoc,mul_inv_cancel_left,map_mul]
    change _ = (L.factor s.v).incl (s.chart (s.chart.symm g)) * _
    rw [ContinuousMulEquiv.apply_symm_apply]
  rw [← LinearEquiv.mul_apply,← map_mul,e,map_mul,LinearEquiv.mul_apply,fix _ (ok _)]

end
end ACSP.LocalGroups
