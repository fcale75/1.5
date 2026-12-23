import ACSP.OrbitInvariantRing

/-! # Chinese remaindering on the graphs

Two different graphs cannot meet in the spectrum of the tensor
product. A maximal ideal containing both graph ideals would give
a field-valued point on which the two actions agree.
-/
namespace ACSP.FreeAction
open scoped TensorProduct
noncomputable section
variable {B G : Type} [CommRing B] [Group G] (ρ : G →* (B ≃+* B))
set_option maxHeartbeats 1300000
local notation "A" => (fixed ρ : Type)

def graphIdeal (g : G) := RingHom.ker (graph ρ g).toRingHom

theorem graph_coprime (h : free ρ) :
    Pairwise (fun g t => IsCoprime (graphIdeal ρ g) (graphIdeal ρ t)) := by
  intro g t ne
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra proper
  obtain ⟨J,maxi,le⟩ := Ideal.exists_le_maximal _ proper
  let _ := Ideal.Quotient.field J
  let v := (Ideal.Quotient.mk J).comp (algebraMap B (B ⊗[A] B))
  have eq (i : G) (hi : graphIdeal ρ i ≤ J) (x : B) :
      v (ρ i x) = Ideal.Quotient.mk J (1 ⊗ₜ[A] x) := by
    apply Ideal.Quotient.eq.mpr
    apply hi
    rw [graphIdeal,RingHom.mem_ker]
    change graph ρ i (algebraMap B (B ⊗[A] B) (ρ i x) - (1 ⊗ₜ[A] x)) = 0
    rw [map_sub,AlgHom.commutes,graph_eval,one_mul]
    exact sub_self _
  apply ne
  exact h _ v g t fun x =>
    (eq g (le_sup_left.trans le) x).trans (eq t (le_sup_right.trans le) x).symm

theorem graph_surjective [Finite G] (h : free ρ) : Function.Surjective (components ρ) := by
  intro y
  obtain ⟨z,hz⟩ := Ideal.exists_forall_sub_mem_ideal (I := graphIdeal ρ)
    (graph_coprime ρ h) (fun i => algebraMap B (B ⊗[A] B) (y i))
  refine ⟨z,funext fun i => ?_⟩
  have e := hz i
  rw [graphIdeal,RingHom.mem_ker] at e
  change graph ρ i (z - algebraMap B (B ⊗[A] B) (y i)) = 0 at e
  rw [map_sub,AlgHom.commutes,sub_eq_zero] at e
  exact e

open scoped Classical in
theorem trace_elements [Finite G] (h : free ρ) :
    ∃ (n : ℕ) (a b : Fin n → B), ∀ g : G, (∑ i, a i * ρ g (b i)) = if g = 1 then 1 else 0 := by
  obtain ⟨z,hz⟩ := graph_surjective ρ h (fun g => if g = 1 then 1 else 0)
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨n,a,b,fun g => ?_⟩
  have e := congrFun hz g
  change graph ρ g (∑ i, a i ⊗ₜ[A] b i) = _ at e
  simpa only [map_sum,graph_eval] using e

end
end ACSP.FreeAction
