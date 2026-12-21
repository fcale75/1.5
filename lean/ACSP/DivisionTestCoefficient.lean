import ACSP.NormalizedFactorTransfer

/-! # The local functional equation for one coefficient on the division algebra

Only the two polynomial degree bounds and the conductor enter the proof.
No assertion about upper numbering or a last break is needed. -/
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

def coefficientCorrespondence : DivisionCorrespondence r.v D where
  corresponds {E} _ _ τ T :=
    let _ : MeasurableSpace D := borel D
    ∃ (x : E) (p : E →ₗ[ℂ] ℂ), p x ≠ 0 ∧
    ∃ (b : D → ℂ) (μ : Measure D), μ.IsAddHaarMeasure ∧
      (∀ u : Dˣ, b u.val = p (τ u x)) ∧ parameterEquation C μ b T

theorem coefficientCorrespondence.fixed [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {E : Type} [AddCommGroup E] [Module ℂ E]
    {τ : Dˣ →* E ≃ₗ[ℂ] E} (sm : Smooth τ)
    {T : InertialData (r.v.adicCompletion F)}
    (rel : (coefficientCorrespondence (r := r) C).corresponds τ T)
    (tr : ∀ w, (T.wildAction w).val.trace = 2) :
    ∃ z : E, z ≠ 0 ∧ ∀ d ∈ principalUnits D, τ d z = z := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  obtain ⟨x,p,nz,b,μ,haar,eval,eq⟩ := rel
  have lc : IsLocallyConstant (fun u : Dˣ => b u.val) := by
    rw [show (fun u : Dˣ => b u.val) = fun u => p (τ u x) from funext eval]
    exact (sm x).comp p
  have fin := ((eq.integrals C μ).expand C μ norm lc).finite C μ norm
  apply fixed_of_constant_coefficient sm (principalSubgroup D)
    (compact_principal_units D).isClosed le_rfl x p nz
  intro u hu
  have same := fin.constant C μ norm T.dim_le (T.tame tr) lc u hu
  have one : b 1 = p x := by simpa using eval 1
  exact (eval u).symm.trans (same.trans one)

end
end ACSP.LocalGroups
