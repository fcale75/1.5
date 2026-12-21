import ACSP.SecondIntegral
import ACSP.LocalFromAxis
import ACSP.PrimeCounting
import ACSP.HamiltonBox

/-! # A character of conductor the ring of integers at the second place -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}

local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}


attribute [local instance] FiniteIdeles.proper
open HamiltonSplit
open scoped Quaternion
variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) (d : Fin 3 → Fˣ)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "Qᵥ" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "dᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

namespace FiniteIsometries
local notation "S" => factors B d
local notation "s" => standard B d
local notation "Q" => IsometryFactors.actions (factors B d) (standard B d)
local notation "M₀" => groups B d
open AmbientPlane.LocalActions ClassSet

variable (J : LocalAlgebras B P)

theorem local_ball (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    ∃ R : Balls.Local (Coeff 2) P.norms.ν.ker Kᵥ, R.d.O = (Oᵥ).toSubring ∧
      R.i = secondLine c d J ∧ R.a = secondAxis c d := by
  have : CompactSpace (Oᵥ).toSubring := FiniteIdeles.local_compact v
  exact Balls.Local.from_axis (Coeff 2) (O := (Oᵥ).toSubring) (Oᵥ).mem_or_inv_mem
    (half v odd) (secondLine c d J) (secondAxis c d) (second_pair c d)

def secondBall (odd : (2 : 𝓞 F) ∉ v.asIdeal) : Balls.Local (Coeff 2) P.norms.ν.ker Kᵥ :=
  (local_ball c d J odd).choose

theorem second_ring (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    (secondBall c d J odd).d.O = (Oᵥ).toSubring := (local_ball c d J odd).choose_spec.1

theorem second_ball_axis (odd : (2 : 𝓞 F) ∉ v.asIdeal) (g : SL Kᵥ) :
    (secondPlace c d).factor.incl ((secondBall c d J odd).a g) =
      (J.axis (Q) ((S).plane_standard s)).action ((secondBall c d J odd).i g) := by
  obtain ⟨_,e,f⟩ := (local_ball c d J odd).choose_spec
  unfold secondBall
  rw [e,f]
  exact second_axis c d J g

theorem norm_classes (cp : CompactSpace (P.norms.ν.ker ⧸ J.points.normOne.range)) :
    CompactClasses J.points.normOne.range := by
  let _ := FiniteIdeles.separated F
  exact CompactClasses.of_kernel (e := P.norms.ν.ker.subtype) IsEmbedding.subtypeVal
    (Subgroup.range_subtype _) P.norms.continuous _ cp

end FiniteIsometries

end
end ACSP.Arithmetic
