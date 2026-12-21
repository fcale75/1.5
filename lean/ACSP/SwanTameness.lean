import ACSP.FirstWildGroup

/-! # The Swan exponent is zero exactly for tame action -/
namespace ACSP.LocalInertia
open Matrix
attribute [local instance] closureNorm ultra
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [ProperSpace K] [Field k] {s : ℕ} {p : ℕ} [Fact p.Prime]
    {τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k}
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

theorem Swan.zero_iff (h : Swan τ s) (small : ‖(p:K)‖ < 1) :
    s = 0 ↔ wild K ≤ τ.ker := by
  refine ⟨?_,Swan.zero _ h⟩
  rintro rfl
  obtain ⟨E,u,m,fd,gal,mem,pos,_,mx,kill,stop,_,sum⟩ := h
  have eq := first_lower E small mem pos mx
  intro g hg
  apply MonoidHom.mem_ker.mpr
  by_cases hm : m = 0
  · rw [hm,eq] at stop
    exact kill g hg (stop g hg)
  rw [mul_zero,swanSum] at sum
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    sum.symm 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm))
  rw [eq] at zero
  have size : 0 < restrictions E (wild K : Set G) := by
    have f : ((fun g : G => fun x : E => g x.val) '' (wild K : Set G)).Finite := by
      apply (Set.finite_range (fun h : Gal(E/K) => fun x : E => (h x).val)).subset
      rintro _ ⟨a,_,rfl⟩
      exact ⟨AlgEquiv.restrictNormalHom E a,funext fun x => a.restrictNormal_commutes E x⟩
    exact (Set.ncard_pos f).mpr ⟨_,1,(wild K).one_mem,rfl⟩
  have le := Nat.sub_eq_zero_iff_le.mp ((Nat.mul_eq_zero.mp zero).resolve_left size.ne')
  have full : fixedColumns τ (wild K : Set G) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rwa [Module.finrank_pi,Fintype.card_fin]
  apply Units.ext
  rw [Units.val_one]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [one_mulVec]
  have fix : Pi.single i 1 ∈ fixedColumns τ (wild K : Set G) := by rw [full]; trivial
  exact fix g hg

end
end ACSP.LocalInertia
