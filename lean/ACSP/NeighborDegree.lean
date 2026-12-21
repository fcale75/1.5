import ACSP.NeighborLine

/-! # Counting the right cosets by lines -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates
noncomputable section
variable {P k A : Type} [Field P] [Field k] {O : Subring P}
    [Group A] [TopologicalSpace A] {U : Subgroup A} (q : HeckePlace U)
    (r : O →+* k) {π : Pˣ} (int : π.val ∈ O)
    (red : ∀ x : O, π.inv * x.val ∈ O ↔ r x = 0)
    (i : GL (Fin 2) P →* A) (level : ∀ g, i g ∈ U ↔ integralGL O g)
    (direction : q.element = i (dilation π))
    (full : ∀ u : U, ∃ g, q.v.incl (q.v.proj u.val) = i g)

include int red level direction full in
theorem count (onto : Function.Surjective r) :
    Nonempty (Option k ≃ Set.range q.coset) := by
  choose b hb using onto
  let f : Option k → Set.range q.coset := fun t =>
    Set.rangeFactorization q.coset ⟨i (rep b t),(level _).mpr (integral b t)⟩
  refine ⟨Equiv.ofBijective f ((Function.bijective_iff_existsUnique _).mpr ?_)⟩
  rintro ⟨_,u,rfl⟩
  obtain ⟨g,hg⟩ := full u
  have hu := q.level _ u.property
  rw [hg,level] at hu
  have eq (t : Option k) : f t = ⟨q.coset u,⟨u,rfl⟩⟩ ↔
      integralGL O ((dilation π)⁻¹ * ((rep b t)⁻¹*g) * dilation π) := by
    rw [← Subtype.val_inj]
    change QuotientGroup.mk (i (rep b t) * q.element) = q.coset u ↔ _
    rw [← q.localRep_coset,HeckePlace.localRep,hg,direction,QuotientGroup.eq,← level]
    simp only [map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]
  simp_rw [eq]
  exact unique r int red b hb hu

variable [IsTopologicalGroup A]

theorem card : q.S.card = Nat.card (Set.range q.coset) := by
  have eq : (q.S : Set A) = Set.range q.rep := Set.ext fun _ => q.mem
  rw [← Set.ncard_coe_finset,eq,Set.ncard_range_of_injective]
  intro x y h
  apply Subtype.ext
  rw [← q.rep_coset,← q.rep_coset,h]

include int red level direction full in
theorem degree [Finite k] (onto : Function.Surjective r) : q.S.card = Nat.card k + 1 := by
  let _ := Fintype.ofFinite k
  rw [card,← Nat.card_congr (count q r int red i level direction full onto).some,
    Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]

end
end ACSP.ClassSet.Neighbor
