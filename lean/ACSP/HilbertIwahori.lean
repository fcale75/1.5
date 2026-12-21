import ACSP.SteinbergTestVector

/-! # The Iwahori-level hypothesis for local–global compatibility at two -/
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
open Steinberg
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) (v.adicCompletion F)

/-- The reduction of an integral invertible matrix is upper triangular
with both diagonal entries nonzero. -/
def GLFactor.iwahori (π : GLFactor v) : Prop :=
  ∃ x : π.V, x ≠ 0 ∧ ∀ k, integralGL (v.adicCompletionIntegers F).toSubring k → lowerSmall k → π.act k x = x

theorem GLFactor.spherical.iwahori {π : GLFactor v} (h : π.spherical) : π.iwahori := by
  obtain ⟨x,nx,fix⟩ := h
  exact ⟨x,nx,fun k i _ => fix k i⟩

set_option maxHeartbeats 2700000
theorem GLFactor.special.iwahori {π : GLFactor v} (h : π.special) : π.iwahori := by
  obtain ⟨χ,unr,f,_,act,line⟩ := h
  have triv (k : G) (hk : integralGL (v.adicCompletionIntegers F).toSubring k) : χ (GeneralLinearGroup.det k) = 1 :=
    unr _ hk.det
  let x : Picard.Principal.space (upperOnes (Fin 2) (K)) diagGL (inducing χ) :=
    ⟨testVector χ,testVector_mem χ (Valued.isOpen_integer _) triv⟩
  refine ⟨f x,fun z => testVector_not_line χ ((line x).mp z),fun k ik small => ?_⟩
  refine (act k x).symm.trans (congrArg f ?_)
  exact Subtype.ext (funext fun g => testVector_right χ g k small (triv k ik))

end
end ACSP.LocalGroups
