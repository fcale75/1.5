import ACSP.ParityMinus
import ACSP.ParityAuxiliary

/-! # The subgroup supported on the prescribed places and one extra place -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles


def supported (P : LocalGroups.LocalNorms (F := F) L) (A : Set Pl) :
    Subgroup P.norms.ν.ker where
  carrier := {a | ∀ w ∉ A, (L.factor w).proj a.val = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := by
    intro a b ha hb w hw
    rw [Subgroup.coe_mul,map_mul,ha w hw,hb w hw,one_mul]
  inv_mem' := by
    intro a ha w hw
    rw [Subgroup.coe_inv,map_inv,ha w hw,inv_one]

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v) {A : Set (HeightOneSpectrum (𝓞 F))}

theorem supported_line (hv : v ∈ A) (g : SL Kᵥ) : secondLine c d J g ∈ supported P A := by
  intro w hw
  rw [← second_SL]
  exact L.disjoint (show w ≠ v from fun e => hw (e.symm ▸ hv)) _

theorem supported_twist (β : Dˣ) (a : P.norms.ν.ker) (ha : a ∈ supported P A) :
    (twistBy J β).symm a ∈ supported P A := by
  intro w hw
  let b := J.points.diagonal β
  change (L.factor w).proj (b⁻¹ * a.val * (b⁻¹)⁻¹) = 1
  rw [map_mul,map_mul,ha w hw,mul_one,map_inv _ b⁻¹,mul_inv_cancel]

theorem supported_commutes (R : ReductionAtTwo B r) (hr : r ∉ A)
    (a : P.norms.ν.ker) (ha : a ∈ supported P A) (g : R.K × signGroup F) :
    Commute (R.withSigns J g) a := by
  apply Commute.symm
  apply R.commutes J
  intro k
  apply Commute.symm
  apply Subtype.ext
  exact (L.factor r).apart _ _ (ha r hr)

theorem supported_apart (S : Set Pl) (good : ∀ q : S, regularAt B q.val) (fin : A.Finite) :
    ∀ᶠ q : S in cofinite, ∀ a ∈ supported P A, ∀ g, Commute ((parityBalls J d S good q).i g) a := by
  filter_upwards [(Counting.cofinite_restrict S).eventually fin.compl_mem_cofinite] with q hq
  intro a ha g
  unfold parityBalls secondBall
  rw [(local_ball (good q).2.some d J (good q).1).choose_spec.2.1]
  apply Subtype.ext
  change Commute (secondLine (good q).2.some d J g).val a.val
  rw [← second_SL]
  exact (L.factor q.val).apart _ _ (ha q.val hq)

end FiniteIsometries
end
end ACSP.Arithmetic

