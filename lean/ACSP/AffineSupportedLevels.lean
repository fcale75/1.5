import ACSP.AffineOutsideLevels
import ACSP.KernelByLevels

/-! # Congruence away from v detects precisely the factors away from v -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Filter Topology
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  Picard.Sim.Away.hausdorff Picard.Sim.Away.disconnected
variable {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
  (d : I → Fˣ) (a b : F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]
local notation "GA" => herm a b d 𝔸ᶠ[F]
local notation "QF" => ScalarPoints.diagonal a b (RingHom.id F) d
local notation "coord" => entries (R := 𝔸ᶠ[F]) a b d
namespace Affine
set_option maxHeartbeats 1800000

variable (v : HeightOneSpectrum (𝓞 F))
local notation "H" => supported d a b v

theorem supported_normal : (H).Normal := by
  constructor
  intro g hg x
  rw [supported,Subgroup.mem_iInf] at hg ⊢
  intro w
  apply MonoidHom.mem_ker.mpr
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp (hg w),mul_one,mul_inv_cancel]

theorem supported_difference (g h : (GA).group) :
    g⁻¹*h ∈ H ↔ ∀ l, ∀ w : Pl, w ≠ v → coord g l w = coord h l w := by
  let f := fun w : Pl => ScalarPoints.push a b d (algebraMap F A)
    (algebraMap F (w.adicCompletion F)) (component w).toRingHom (component w).comp_algebraMap
  have e (w : Pl) (x : (GA).group) (l) :
      entries (R := w.adicCompletion F) a b d (f w x) l = coord x l w :=
    entries_push a b d (component w) x l
  rw [supported,Subgroup.mem_iInf]
  constructor
  · intro m l w ne
    have eq := MonoidHom.mem_ker.mp (m ⟨w,ne⟩)
    change f w (g⁻¹*h) = 1 at eq
    rw [map_mul,map_inv,inv_mul_eq_one] at eq
    rw [← e,← e,eq]
  intro m w
  apply MonoidHom.mem_ker.mpr
  change f w.val (g⁻¹*h) = 1
  rw [map_mul,map_inv,inv_mul_eq_one]
  apply entries_injective a b d
  exact funext fun l => (e w.val g l).trans ((m l w.val w.property).trans (e w.val h l).symm)

theorem levelOutside_saturated (g h : (GA).group) (hg : g⁻¹*h ∈ H) (n : ℕ+) :
    g ∈ levelOutside d a b v n ↔ h ∈ levelOutside d a b v n := by
  rw [levelOutside_iff,levelOutside_iff]
  refine forall_congr' fun l => forall_congr' fun w => forall_congr' fun ne => ?_
  rw [(supported_difference d a b v g h).mp hg l w ne]

theorem levelOutside_separates (g : (GA).group) :
    (∀ n, g ∈ levelOutside d a b v n) ↔ g ∈ H := by
  have eq := supported_difference d a b v 1 g
  rw [inv_one,one_mul] at eq
  rw [eq]
  constructor
  · intro m l w ne
    exact (sub_eq_zero.mp (IntegralRows.all_divisible w _
      (fun n => (levelOutside_iff d a b v n g).mp (m n) l w ne))).symm
  intro m n
  apply (levelOutside_iff d a b v n g).mpr
  intro l w ne
  rw [m l w ne,sub_self,mul_zero]
  exact zero_mem _

theorem supported_closed :
    letI := TopologicalSpace.induced (coord) inferInstance
    IsClosed ((H) : Set (GA).group) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  have eq : ((H) : Set (GA).group) = ⋂ n, levelOutside d a b v n := by
    ext x
    rw [Set.mem_iInter]
    exact (levelOutside_separates d a b v x).symm
  rw [eq]
  exact isClosed_iInter fun n => (levelOutside_clopen d a b v n).isClosed

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
