import ACSP.OrbitTraceSplitting

/-! # The double fibre product is the disjoint union of the graphs

The trace family reconstructs any tensor from its values on the graphs.
-/
namespace ACSP.FreeAction
open scoped TensorProduct
noncomputable section
variable {B G : Type} [CommRing B] [Group G] (ρ : G →* (B ≃+* B))
set_option maxHeartbeats 1300000
local notation "A" => (fixed ρ : Type)

variable [Fintype G]

open scoped Classical in
theorem recover_tensor {n : ℕ} (a b : Fin n → B)
    (e : ∀ g, (∑ i, a i * ρ g (b i)) = if g = 1 then 1 else 0)
    (z : B ⊗[A] B) :
    (∑ i, (∑ g, components ρ z g * ρ g (b i)) ⊗ₜ[A] a i) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,TensorProduct.add_tmul,hx,hy]
  | tmul x y =>
    have scalar (i : Fin n) :
        (∑ g, components ρ (x ⊗ₜ[A] y) g * ρ g (b i)) = (trace ρ (b i * y)) • x := by
      change _ = (trace ρ (b i * y)).val * x
      rw [trace_val,Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by rw [components_eval,map_mul]; ac_rfl
    simp only [scalar,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,reconstruct ρ a b e]

theorem graph_injective (h : free ρ) : Function.Injective (components ρ) := by
  obtain ⟨n,a,b,e⟩ := trace_elements ρ h
  intro x y eq
  exact (recover_tensor ρ a b e x).symm.trans (by rw [eq,recover_tensor ρ a b e])

def graphEquiv (h : free ρ) : B ⊗[A] B ≃ₐ[B] (G → B) :=
  AlgEquiv.ofBijective (components ρ) ⟨graph_injective ρ h,graph_surjective ρ h⟩

end
end ACSP.FreeAction
