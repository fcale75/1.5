import ACSP.HilbertFrobeniusSemisimplification
import ACSP.HilbertOddInputs

/-! # The odd-place inputs with the half determinant twist made explicit

The representation has trivial infinity type on the definite algebra.
Its transfer is regular algebraic of weight zero in BLGGT notation.
Only Theorem 2.1.1(2) is needed here. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module


open ClassSet LocalGroups RealIsometries QuadraticForms




open FiniteIdeles OddDivision

def weightTwoAway (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (e : PadicAlgCl 2 ≃+* ℂ) : Prop :=
  ∀ π ∈ forms, ∃ ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2),
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    ∀ w : HeightOneSpectrum (𝓞 F), AwayFromTwo w → (ll w (π w)).compatible e ρ

theorem weightTwoAway.matches {forms : Set (FiniteFactors F)} {ll : Correspondence F}
    {e : PadicAlgCl 2 ≃+* ℂ} (h : weightTwoAway forms ll e) :
    HilbertCompatibility forms ll e := by
  intro π m
  obtain ⟨ρ,ct,comp⟩ := h π m
  exact ⟨ρ,ct,fun w odd => (comp w odd).matches⟩

def OddPlaceInputs (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (jl : DivisionJL r.v r.completion.Carrier),
    GlobalJL (r := r.divisionPlace)
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) forms jl ∧
    PrincipalParameter ll ∧
    (∀ e : PadicAlgCl 2 ≃+* ℂ, weightTwoAway forms ll e) ∧
    DivisionJL.depth ll jl

variable {r : RamifiedPrime B} {norm : B.NormTheorem}

set_option maxHeartbeats 4800000
theorem OddPlaceInputs.hilbert (h : OddPlaceInputs r norm) : HilbertOddInputs r norm := by
  obtain ⟨forms,ll,jl,tr,sph,gal,dep⟩ := h
  exact ⟨forms,ll,jl,tr,sph,fun e => (gal e).matches,dep⟩

end
end ACSP.Arithmetic
