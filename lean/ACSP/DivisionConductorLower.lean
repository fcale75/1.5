import ACSP.DivisionMonomialEquation
import ACSP.TameFactorTransfer

/-! # Every irreducible factor of dimension greater than two has conductor at least three

Only the functional equation for the representation enters. The integer 2-a
is a convenient upper bound on the degree of the constant polynomial 1 when
a ≤ 2. It involves no information about the Galois representation. -/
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

open MeasureTheory
variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)


variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {τ : Dˣ →* E ≃ₗ[ℂ] E}
    [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    (sm : Smooth τ) (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (large : 2 < Module.finrank ℂ E)
local notation "qv" => r.v.asIdeal.absNorm
local notation "rootq" => (Real.sqrt r.v.asIdeal.absNorm : ℂ)

include norm sm irr large in
theorem DivisionFactors.conductor_gt_two {fac : DivisionFactors}
    (h : fac.standard (r := r) C τ) (fe : fac.functionalEquation (r := r) C τ) :
    2 < fac.conductor := by
  by_contra! small
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  have : Nontrivial E := (Module.finrank_pos_iff_of_free ℂ E).mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  classical
  let b := fun u : D => if h : u ≠ 0 then p (τ (Units.mk0 u h) x) else 0
  have hb (u : Dˣ) : b u.val = p (τ u x) := by simp [b,u.ne_zero]
  obtain ⟨μ,haar,eq⟩ := DivisionFactors.monomial (r := r) C norm sm irr large h fe x p b hb
  have lc : IsLocallyConstant (fun u : Dˣ => b u.val) := by
    rw [show (fun u : Dˣ => b u.val) = fun u => p (τ u x) from funext hb]
    exact (sm x).comp p
  have fin := (eq.expand C μ norm lc).finite C μ norm
  have same (u : Dˣ) (hu : u ∈ principalSubgroup D) : p (τ u x) = p x := by
    have a := fin.constant C μ norm (by omega) (by omega) lc u hu
    have one : b 1 = p x := by simpa using hb 1
    exact (hb u).symm.trans (a.trans one)
  obtain ⟨y,ny,fix⟩ := fixed_of_constant_coefficient sm (principalSubgroup D)
    (compact_principal_units D).isClosed le_rfl x p (by rw [hp]; exact one_ne_zero) same
  exact ny (principal_no_fixed C norm irr large fix)

variable (recD : DivisionCorrespondence r.v D)

/-- At this place the numerical inequality suffices. Euler factors
are defined entirely on the representation side. -/
def divisionConductorBound : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
    2 < Module.finrank ℂ E → ∀ T, recD.corresponds τ T →
      ∃ fac : DivisionFactors, fac.standard (r := r) C τ ∧
        fac.functionalEquation (r := r) C τ ∧ fac.conductor ≤ T.conductor

include norm in
theorem divisionConductorBound.tame (bound : divisionConductorBound (r := r) C recD) :
    tameFixedVectors (r := r) recD := by
  intro E _ _ _ τ sm ir large T rel tr
  obtain ⟨fac,h,fe,le⟩ := bound τ sm ir large T rel
  have gt := DivisionFactors.conductor_gt_two (r := r) C norm sm ir large h fe
  rw [T.tame tr] at le
  omega

end
end ACSP.LocalGroups
