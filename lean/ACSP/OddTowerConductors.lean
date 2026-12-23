import ACSP.HurwitzOddConductors
import ACSP.WeightTwoConductors
import ACSP.SplitCuspidalParity
import ACSP.LocalInvariants

/-! # The transfer input at odd places for the Hamilton algebra over F -/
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

def OddTowerTransfer (J : LocalAlgebras B P) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F) (a : Conductors F)
      (ι : PadicAlgCl 2 ≃+* ℂ),
    OddSplitJL J forms ∧ PrincipalParameter ll ∧ NewvectorLevels forms a ∧
    LocalConductors forms ll a ∧
    ∀ π ∈ forms, ∃ ρ : Galois F →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl 2),
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), AwayFromTwo w → (ll w (π w)).tameCompatible ι ρ

omit [IsTotallyReal F] in
set_option maxHeartbeats 3900000 in
theorem OddTowerTransfer.conductors (transfer : OddTowerTransfer J)
    (hd : B.definite) (law : B.NormTheorem)
    (d : Fin 3 → Fˣ) : SplitConductors d J := by
  obtain ⟨forms,ll,a,ι,jl,sph,nv,cond,glob⟩ := transfer
  have attach : HilbertWithConductors forms ll a ι := by
    intro π m
    obtain ⟨ρ,ct,comp⟩ := glob π m
    exact ⟨ρ,ct,fun w odd => ⟨(comp w odd).compatible.matches,
      (comp w odd).conductor (cond π m w odd)⟩⟩
  exact jl.conductors sph nv attach hd law d

end
end ACSP.Arithmetic.FiniteIsometries
