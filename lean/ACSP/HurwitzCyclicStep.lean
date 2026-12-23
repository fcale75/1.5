import ACSP.HurwitzCollection

/-!
# Collecting a power on the left

If the commutator of x with each old generator belongs to the old
subgroup and commutes with x, adjoining x adds at most one exponent.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

theorem collect_power {S : Set G} {x g : G}
    (h : ∀ y ∈ S, bracket x y ∈ Subgroup.closure S ∧ Commute x (bracket x y))
    (hg : g ∈ Subgroup.closure (insert x S)) :
    ∃ n : ℤ, ∃ y ∈ Subgroup.closure S, g = x^n * y := by
  have a : Preserves S x := by
    intro y hy
    have e : x * y * x⁻¹ = y * bracket x y := by
      calc
        _ = y * (x * bracket x y * x⁻¹) := by rw [bracket]; group
        _ = _ := by rw [(h y hy).2.mul_inv_cancel]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hy) (h y hy).1
  have b : Preserves S x⁻¹ := by
    intro y hy
    rw [show x⁻¹*y*(x⁻¹)⁻¹ = y * (bracket x y)⁻¹ by rw [bracket]; group]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hy) (Subgroup.inv_mem _ (h y hy).1)
  rw [← Set.union_singleton] at hg
  obtain ⟨u,hu,v,hv,e⟩ := collect_blocks (S := S) (T := {x})
    (fun z hz => by rw [show z = x from hz]; exact ⟨a,b⟩)
    (Subgroup.inv_mem _ hg)
  obtain ⟨m,rfl⟩ := Subgroup.mem_closure_singleton.mp hv
  exact ⟨-m,u⁻¹,Subgroup.inv_mem _ hu,by rw [zpow_neg,← mul_inv_rev,e,inv_inv]⟩

theorem collect_commuting {S : Set G} {x g : G}
    (h : ∀ y ∈ S, Commute x y)
    (hg : g ∈ Subgroup.closure (insert x S)) :
    ∃ n : ℤ, ∃ y ∈ Subgroup.closure S, g = x^n * y := by
  apply collect_power _ hg
  intro y hy
  rw [(Thirteen.bracket_comm _ _).mpr (h _ hy)]
  exact ⟨Subgroup.one_mem _,Commute.one_right _⟩

end
end ACSP.Hurwitz.Words
