import ACSP.GenericPointDenominator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Finite sums of products under translation -/
namespace ACSP.GenericPoint
noncomputable section
variable {G : Type} [Group G] (A : Subalgebra ℚ (G → ℚ))
set_option maxHeartbeats 1700000

def separates (f : G → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a c : I → A),
    ∀ x y : G, f (x*y) = ∑ i, (a i).val x * (c i).val y

def stable : Prop :=
  ∀ f ∈ A, separates A f ∧ (fun x => f x⁻¹) ∈ A

theorem of_generators {S : Set (G → ℚ)} (h : A = Algebra.adjoin ℚ S)
    (base : ∀ f ∈ S, separates A f ∧ (fun x => f x⁻¹) ∈ A) : stable A := by
  intro f hf
  rw [h] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact base f hf
  | algebraMap r =>
    refine ⟨⟨Unit,inferInstance,fun _ => algebraMap ℚ A r,fun _ => 1,fun x y => ?_⟩,
      A.algebraMap_mem r⟩
    simp
  | add f g _ _ hf hg =>
    obtain ⟨⟨I,i,a,c,e⟩,u⟩ := hf
    obtain ⟨⟨J,j,b,d,k⟩,v⟩ := hg
    refine ⟨⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim c d,fun x y => ?_⟩,A.add_mem u v⟩
    simp only [Pi.add_apply,e,k,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  | mul f g _ _ hf hg =>
    obtain ⟨⟨I,i,a,c,e⟩,u⟩ := hf
    obtain ⟨⟨J,j,b,d,k⟩,v⟩ := hg
    refine ⟨⟨I × J,inferInstance,fun t => a t.1*b t.2,fun t => c t.1*d t.2,
      fun x y => ?_⟩,A.mul_mem u v⟩
    simp only [Pi.mul_apply,e,k,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,
      Subalgebra.coe_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    exact mul_mul_mul_comm _ _ _ _

theorem translate (h : stable A) (f : G → ℚ) (hf : f ∈ A) (y : G) :
    (fun x => f (x*y)) ∈ A := by
  obtain ⟨I,i,a,c,e⟩ := (h f hf).1
  have eq : (fun x => f (x*y)) = ∑ j, (c j).val y • (a j).val := by
    funext x
    simp only [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eq]
  exact A.sum_mem fun j _ => A.smul_mem (a j).property _

end
end ACSP.GenericPoint
