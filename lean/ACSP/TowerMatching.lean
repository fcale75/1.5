import ACSP.InfiniteSplitTransfers
import ACSP.SplitEpsilonTowers
import ACSP.OddTowerParity
import ACSP.OddTowerConductors
import ACSP.HurwitzClassicalInputs

/-! # Hamilton towers with split conductor supplied by epsilon matching alone -/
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

def MatchingTower (J : LocalAlgebras B P) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
      (ι : PadicAlgCl 2 ≃+* ℂ),
    OddSplitJL J forms ∧ PrincipalParameter ll ∧ MatchesExponent forms ll ∧
    ∀ π ∈ forms, ∃ ρ : Galois F →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl 2),
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), AwayFromTwo w → (ll w (π w)).tameCompatible ι ρ

omit [IsTotallyReal F] in
theorem MatchingTower.epsilon (h : MatchingTower J) (sp : B.splitAway) : EpsilonTower J := by
  obtain ⟨forms,ll,ι,jl,sph,cmp,glob⟩ := h
  exact ⟨InfiniteOddFactors forms,ll,ι,jl.infinite sp,sph,cmp.restrict,fun π m => glob π m.1⟩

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

theorem oddTransfer_of_matching (h : MatchingTower (J₀)) : OddTransfer :=
  (h.epsilon (TheoremB.split_odd_hamilton rfl rfl)).transfer

end
end ACSP.Hurwitz.Arithmetic.LocalOrder

