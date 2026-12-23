import ACSP.WhittakerComparison
import ACSP.OddTowerConductors
import ACSP.HurwitzClassicalInputs

/-! # The split epsilon comparison suffices in the Hamilton towers -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter OddDivision
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "δ₀" => diagonal B d

open LocalGroups FiniteIdeles ClassSet

def WhittakerTower (J : LocalAlgebras B P) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
      (ι : PadicAlgCl 2 ≃+* ℂ),
    OddSplitJL J forms ∧ PrincipalParameter ll ∧ WhittakerComparison forms ll ∧
    ∀ π ∈ forms, ∃ ρ : Galois F →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl 2),
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), AwayFromTwo w → (ll w (π w)).tameCompatible ι ρ

omit [IsTotallyReal F] in
theorem WhittakerTower.transfer (h : WhittakerTower J) : OddTowerTransfer J := by
  obtain ⟨forms,ll,ι,jl,sph,cmp,glob⟩ := h
  obtain ⟨a,nv,cond⟩ := cmp.conductors
  exact ⟨forms,ll,a,ι,jl,sph,nv,cond,glob⟩

end
end ACSP.Arithmetic.FiniteIsometries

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

theorem oddTransfer_of_whittaker (h : WhittakerTower (J₀)) : OddTransfer :=
  h.transfer

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
