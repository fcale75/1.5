import ACSP.DivisionFourierTail
import ACSP.CoefficientInvariants
import ACSP.OneLevelGalois

/-! # From the local functional equation of one coefficient to an invariant form -/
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


open MeasureTheory
variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

def HaarCoefficient (W : Submodule ℂ (L.H → ℂ)) (a m : ℕ) : Prop :=
  let _ : MeasurableSpace D := borel D
  ∃ (μ : Measure D), μ.IsAddHaarMeasure ∧
    ∃ f ∈ W, ∃ (y : L.H) (b : D → ℂ), f y ≠ 0 ∧
      (∀ u : Dˣ, b u.val = f (y * r.factor.incl u)) ∧ localEquation C μ b a m

variable {a m : ℕ} [IsUltrametricDist D] [ProperSpace D]

theorem HaarCoefficient.invariant (norm : ∀ x, ‖x‖ = C.absolute x)
    {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent Γ W)
    (h : HaarCoefficient (r := r) C W a m) (dim : m ≤ 2) (tame : a = 2-m) :
    ∃ z ∈ W, z ≠ 0 ∧ ∀ d ∈ principalUnits D, ∀ y, z (y*r.factor.incl d) = z y := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  obtain ⟨μ,haar,f,hf,y,b,ne,eval,eq⟩ := h
  let π := Shear.restrict (regular L.H ℂ) W c.stable
  let τ := π.comp r.factor.incl
  have sm : Smooth τ := by
    intro x
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro d
    filter_upwards [((c.smooth x.val x.property).comp_continuous r.inc).eventually_eq d] with u e
    exact Subtype.ext e
  let p : W →ₗ[ℂ] ℂ := (LinearMap.proj y).comp W.subtype
  let x : W := ⟨f,hf⟩
  have lc : IsLocallyConstant (fun u : Dˣ => b u.val) := by
    rw [show (fun u : Dˣ => b u.val) = fun u => p (τ u x) from funext eval]
    exact (sm x).comp p
  have same (u : Dˣ) (hu : u ∈ principalSubgroup D) : p (τ u x) = p x := by
    have e := (eq.finite C μ norm).constant C μ norm dim tame lc u hu
    have one : b 1 = f y := by simpa using eval 1
    exact (eval u).symm.trans (e.trans one)
  obtain ⟨z,nz,fix⟩ := fixed_of_constant_coefficient sm (principalSubgroup D)
    (compact_principal_units D).isClosed le_rfl x p ne same
  exact ⟨z.val,z.property,fun e => nz (Subtype.ext e),fun d hd =>
    congrFun (congrArg Subtype.val (fix d hd))⟩

end
end ACSP.LocalGroups
