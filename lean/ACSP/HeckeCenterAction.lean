import ACSP.CosetInduction

/-! # Specialization of the smooth center at an open subgroup

Realize the Hecke algebra as equivariant endomorphisms of k[G/K].
The image of the basis vector at K gives a single finite sum of
cosets which acts on the fixed vectors of every smooth module.
-/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {G k Z : Type} [Group G] [Field k] [CommRing Z]
    (K : Subgroup G)
local notation "X" => G ⧸ K
local notation "M" => (G ⧸ K) →₀ k

def hecke (K : Subgroup G) (k : Type) [Field k] :
    Subring (Module.End k ((G ⧸ K) →₀ k)) where
  carrier := {u | ∀ g x, u (perm K k g x) = perm K k g (u x)}
  zero_mem' := by intro g x; simp
  one_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv g x
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,hu,hv]
  neg_mem' := by
    intro u hu g x
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,hu]
  mul_mem' := by
    intro u v hu hv g x
    rw [Module.End.mul_apply,Module.End.mul_apply,hv,hu]

variable [TopologicalSpace G] [IsTopologicalGroup G] (op : IsOpen (K : Set G))
    (C : SmoothCenter G k Z)

def specialize (op : IsOpen (K : Set G)) : Z →+* hecke K k :=
  (C.act (perm K k) (smooth K op)).codRestrict (hecke K k)
    (fun z g x => (C.commutes _ _ z g x).symm)

theorem hecke_central (z : Z) (u : hecke K k) :
    Commute (specialize K C op z) u := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (C.natural (perm K k) (perm K k) (smooth K op) (smooth K op)
    u.val u.property z x).symm

def coefficients (op : IsOpen (K : Set G)) (z : Z) : M :=
  (specialize K C op z).val (Finsupp.single (QuotientGroup.mk 1) 1)

theorem biinvariant (z : Z) (g : G) (hg : g ∈ K) :
    perm K k g (coefficients K C op z) = coefficients K C op z := by
  rw [coefficients,← (specialize K C op z).property,basis]
  have h : g • (QuotientGroup.mk (1:G) : X) = QuotientGroup.mk (1:G) := by
    change (QuotientGroup.mk (g*1) : X) = _
    rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
    exact hg
  rw [h]

variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (sm : Smooth ρ) {v : V}

theorem fixed_action (z : Z) (fix : ∀ a ∈ K, ρ a v = v) :
    C.act ρ sm z v = evaluate ρ fix (coefficients K C op z) := by
  have e := C.natural (perm K k) ρ (smooth K op) sm (evaluate ρ fix)
    (evaluate_equivariant ρ fix) z (Finsupp.single (QuotientGroup.mk 1) 1)
  rw [evaluate_point,map_one,one_smul] at e
  exact e.symm

theorem finite_formula (z : Z) (fix : ∀ a ∈ K, ρ a v = v) (r : (X) → G)
    (rep : ∀ x, QuotientGroup.mk (r x) = x) :
    C.act ρ sm z v = ∑ x ∈ (coefficients K C op z).support,
      coefficients K C op z x • ρ (r x) v := by
  rw [fixed_action K op C ρ sm z fix,evaluate,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x _
  have h : orbit ρ fix x = ρ (r x) v :=
    congrArg (orbit ρ fix) (rep x).symm
  rw [h]

end
end ACSP.Picard.CosetInduction
