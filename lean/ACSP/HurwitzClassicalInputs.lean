import ACSP.HurwitzParity
import ACSP.HurwitzSurface
import ACSP.HurwitzOddConductors
import ACSP.WeightTwoConductors

/-! # Classical transfer for Hamilton's algebra over the rationals

Only the odd finite places enter the local comparison. The representation
is the same for all of them. We need neither monodromy at 2 nor an
integral comparison theorem there.
-/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open FiniteIsometries
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision
open LocalGroups FiniteIdeles ClassSet
local notation "J₀" => FiniteQuaternions.algebras hamilton hamilton_norms
  (FiniteQuaternions.ordinary hamilton)

def OddTransfer : Prop :=
  ∃ (forms : Set (FiniteFactors ℚ)) (ll : Correspondence ℚ) (a : Conductors ℚ)
      (ι : PadicAlgCl 2 ≃+* ℂ),
    OddSplitJL (J₀) forms ∧ PrincipalParameter ll ∧ NewvectorLevels forms a ∧
    LocalConductors forms ll a ∧
    ∀ π ∈ forms, ∃ ρ : Galois ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl 2),
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      ∀ w : HeightOneSpectrum (𝓞 ℚ), AwayFromTwo w → (ll w (π w)).tameCompatible ι ρ

set_option maxHeartbeats 4700000 in
theorem OddTransfer.arithmetic (transfer : OddTransfer)
    (central : TheoremB.arithmeticC ℚ) (spectral : TheoremB.spectralInputs ℚ) :
    ArithmeticInputs (J₀) := by
  obtain ⟨forms,ll,a,ι,jl,sph,nv,cond,glob⟩ := transfer
  have attach : HilbertWithConductors forms ll a ι := by
    intro π m
    obtain ⟨ρ,ct,comp⟩ := glob π m
    exact ⟨ρ,ct,fun w odd => ⟨(comp w odd).compatible.matches,
      (comp w odd).conductor (cond π m w odd)⟩⟩
  exact arithmetic_of_surfaces
    (hamilton_definite_data (jl.conductors sph nv attach hamilton_definite hamilton_norms signature))
    central (hamilton_surfaces spectral)

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
