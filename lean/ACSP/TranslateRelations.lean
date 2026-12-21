import ACSP.SmoothCenter

/-! # Finite relations among translates pass to cyclic quotients

If a vector generates a quotient in a principal series, every
relation between its translates holds between the right translates
of the corresponding function.
-/
namespace ACSP.Picard.SimpleQuotient
open Weil Generation
noncomputable section
variable {G V k T : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    {ρ : G →* V ≃ₗ[k] V} {x : V} (Q : SimpleQuotient ρ x)
    {J : Type} [Fintype J] (a : J → G) (c : J → k)

theorem relation (h : ∑ j, c j • ρ (a j) x = 0) :
    ∑ j, c j • Q.σ (a j) (Q.N.mkQ (generator ρ x)) = 0 := by
  let y (j : J) : cyclic ρ x :=
    ⟨ρ (a j) x,orbit_stable ρ x (a j) _ (generator ρ x).property⟩
  have e : ∑ j, c j • y j = 0 := by
    apply (cyclic ρ x).subtype_injective
    rw [map_sum,map_zero]
    simp only [map_smul]
    exact h
  have p := congrArg Q.N.mkQ e
  rw [map_sum,map_zero] at p
  simp only [map_smul] at p
  simp only [Q.act]
  exact p

variable [TopologicalSpace G] [CommGroup T] [TopologicalSpace T]
    {U : Subgroup G} {τ : T →* G} {K : Set G}

theorem translate_relation (A : Induced Q.σ U τ K (Q.N.mkQ (generator ρ x)))
    (h : ∑ j, c j • ρ (a j) x = 0) (g : G) :
    ∑ j, c j * A.f (Q.N.mkQ (generator ρ x)) (g * a j) = 0 := by
  have p := congrArg A.f (Q.relation a c h)
  rw [map_sum,map_zero] at p
  have e := congrFun p g
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A.equiv,Pi.zero_apply] using e

end
end ACSP.Picard.SimpleQuotient
