import ACSP.DivisionTransferConductors
import ACSP.OddPlaceInputs

/-! # One complex identification and conductors suffice at an odd division place -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open QuadraticForms
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}

variable {J} {jl : DivisionJL r.v D} {forms : Set (FiniteFactors F)}

theorem GlobalJL.onForms (transfer : GlobalJL (r := r) J forms jl) :
    GlobalJL (r := r) J forms (DivisionJL.onForms forms jl) := by
  intro W c σ ad χ sm fc rat sc
  obtain ⟨π,mem,split,Y,_,_,_,_,υ,su,iu,fu,loc⟩ := transfer W c ad χ sm fc rat sc
  exact ⟨π,mem,split,Y,inferInstance,inferInstance,inferInstance,inferInstance,υ,su,iu,fu,
    loc,π,mem,rfl⟩

end
end ACSP.LocalGroups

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

def OddConductorInputs (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (a : Conductors F) (jl : DivisionJL r.v r.completion.Carrier),
    GlobalJL (r := r.divisionPlace)
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) forms jl ∧
    PrincipalParameter ll ∧
    (∃ e : PadicAlgCl 2 ≃+* ℂ, weightTwoAway forms ll e) ∧
    LocalConductors forms ll a ∧ DivisionJL.conductors a jl

variable {r : RamifiedPrime B} {norm : B.NormTheorem}

set_option maxHeartbeats 4800000

theorem OddConductorInputs.transfer (h : OddConductorInputs r norm) :
    AlgebraicTransfer r norm := by
  obtain ⟨forms,ll,a,jl,tr,sph,⟨e,gal⟩,artin,level⟩ := h
  have odd := (FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd
  exact ⟨transferredTypes ll (DivisionJL.onForms forms jl),e,
    GlobalJL.local_global (r := r.divisionPlace) (GlobalJL.onForms (r := r.divisionPlace) tr)
      odd sph gal.matches,DivisionJL.conductors.tame level artin odd⟩

end
end ACSP.Arithmetic
