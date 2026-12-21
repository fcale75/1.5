import ACSP.AffineOmitComponent

/-! # The principal congruences are cofinal away from one place -/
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
local notation "V" => levelOutside d a b v

omit [DecidableEq I] in
theorem levelOutside_mul (n m : ℕ+) : (V) (n*m) ⊆ (V) n := by
  intro g hg
  apply (levelOutside_iff d a b v n g).mpr
  intro l w ne
  let K := w.adicCompletion F
  let f := algebraMap F K
  have h := (levelOutside_iff d a b v (n*m) g).mp hg l w ne
  have eq : f (n.val:F)⁻¹ = (m.val:K) * f ((n*m).val:F)⁻¹ := by
    rw [PNat.mul_coe,Nat.cast_mul,map_inv₀,map_inv₀,map_mul,map_natCast,map_natCast,
      mul_inv_rev,← mul_assoc,mul_inv_cancel₀,one_mul]
    exact Nat.cast_ne_zero.mpr m.ne_zero
  rw [eq,mul_assoc]
  exact mul_mem (show (m.val:K) ∈ w.adicCompletionIntegers F from
    natCast_mem (w.adicCompletionIntegers F).toSubring m.val) h

theorem integral_representative {g : (GA).group} (hg : g ∈ (V) 1) :
    ∃ y ∈ integralBall d a b, y⁻¹*g ∈ H := by
  obtain ⟨y,mem,one⟩ := remove_component d a b v g
  refine ⟨y,?_,mem⟩
  have hy := (levelOutside_saturated d a b v y g mem 1).mpr hg
  intro l w
  change coord y l w - coord 1 l w ∈ w.adicCompletionIntegers F
  by_cases e : w = v
  · subst w
    rw [one l,sub_self]
    exact zero_mem _
  simpa using (levelOutside_iff d a b v 1 y).mp hy l w e

theorem principal_inside :
    letI := TopologicalSpace.induced (coord) inferInstance
    ∀ [IsTopologicalGroup (GA).group] [(H).Normal] (U : OpenSubgroup ((GA).group ⧸ H)),
      ∃ n, (V) n ⊆ (QuotientGroup.mk' (H)) ⁻¹' (U : Set ((GA).group ⧸ H)) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  intro _ _ U
  let q := QuotientGroup.mk' (H)
  have : T2Space (GA).group := (coordinates_closed d a b).toIsEmbedding.t2Space
  let T := integralBall d a b ∩ (q ⁻¹' (U : Set ((GA).group ⧸ H)))ᶜ
  have cp : IsCompact T := (integralBall_compact d a b).inter_right
    (U.isOpen.preimage (show Continuous q from QuotientGroup.continuous_mk)).isClosed_compl
  have dir : Directed (· ⊇ ·) (V) := by
    intro n m
    exact ⟨n*m,levelOutside_mul d a b v n m,by rw [mul_comm]; exact levelOutside_mul d a b v m n⟩
  have miss : Disjoint T (⋂ n, (V) n) := by
    apply Set.disjoint_left.mpr
    intro g hg all
    have e : q g = 1 := (QuotientGroup.eq_one_iff g).mpr
      ((levelOutside_separates d a b v g).mp (Set.mem_iInter.mp all))
    exact hg.2 (show q g ∈ U by rw [e]; exact U.one_mem)
  obtain ⟨n,hn⟩ := cp.elim_directed_family_closed (V)
    (fun i => (levelOutside_clopen d a b v i).isClosed) miss dir
  refine ⟨n,?_⟩
  intro g hg
  obtain ⟨y,hy,eq⟩ := integral_representative d a b v
    (show g ∈ (V) 1 from by apply levelOutside_mul d a b v 1 n; simpa using hg)
  have e : q y = q g := QuotientGroup.eq.mpr eq
  change q g ∈ U
  rw [← e]
  by_contra no
  exact Set.disjoint_left.mp hn ⟨hy,no⟩ ((levelOutside_saturated d a b v y g eq n).mpr hg)

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
