import Mathlib.LinearAlgebra.StdBasis
import ACSP.OrbitGraphSeparation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! # A trace splitting, without dividing by the group order

Separate the identity graph from the others. The resulting tensors give
a dual family for the trace even when the characteristic divides |G|.
-/
namespace ACSP.FreeAction
open scoped TensorProduct
noncomputable section
variable {B G : Type} [CommRing B] [Group G] (ρ : G →* (B ≃+* B))
set_option maxHeartbeats 1300000
local notation "A" => (fixed ρ : Type)

variable [Fintype G]

def trace (x : B) : A :=
  ⟨∑ g, ρ g x,fun h => by
    rw [map_sum]
    simpa only [Equiv.coe_mulLeft,map_mul,RingAut.mul_apply] using
      (Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x))⟩

theorem trace_val (x : B) : (trace ρ x).val = ∑ g, ρ g x := rfl

def pairing (b : B) : B →ₗ[A] A where
  toFun x := trace ρ (b * x)
  map_add' x y := by
    apply Subtype.ext
    change (trace ρ _).val = (trace ρ _).val + (trace ρ _).val
    simp only [trace_val,mul_add,map_add,Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    change (trace ρ (b * (c.val * x))).val = c.val * (trace ρ (b * x)).val
    rw [mul_left_comm,trace_val,trace_val,Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [map_mul,c.property g]

open scoped Classical in
theorem reconstruct {n : ℕ} (a b : Fin n → B)
    (e : ∀ g, (∑ i, a i * ρ g (b i)) = if g = 1 then 1 else 0) (x : B) :
    (∑ i, (trace ρ (b i * x)) • a i) = x := by
  calc
    _ = ∑ i, ∑ g, a i * ρ g (b i) * ρ g x := by
      apply Finset.sum_congr rfl
      intro i _
      change (trace ρ (b i * x)).val * a i = _
      rw [trace_val,mul_comm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [map_mul,mul_assoc]
    _ = ∑ g, (∑ i, a i * ρ g (b i)) * ρ g x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = x := by simp [e]

theorem trace_split (h : free ρ) :
    ∃ (n : ℕ) (i : B →ₗ[A] (Fin n → A)) (s : (Fin n → A) →ₗ[A] B),
      s.comp i = LinearMap.id := by
  obtain ⟨n,a,b,e⟩ := trace_elements ρ h
  refine ⟨n,LinearMap.pi fun j => pairing ρ (b j),Fintype.linearCombination A a,?_⟩
  ext x
  exact reconstruct ρ a b e x

theorem finite_projective (h : free ρ) : Module.Finite A B ∧ Module.Projective A B := by
  obtain ⟨n,i,s,e⟩ := trace_split ρ h
  have sur : Function.Surjective s := fun x => ⟨i x,DFunLike.congr_fun e x⟩
  exact ⟨Module.Finite.of_surjective s sur,Module.Projective.of_split i s e⟩

end
end ACSP.FreeAction
