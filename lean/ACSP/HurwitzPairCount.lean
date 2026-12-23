import ACSP.HurwitzOrderedPairs

/-! # The number of possible first pairs -/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)

variable [Finite F] [Finite V]

omit [Finite F] in
theorem nonzero_count : Nat.card {x : V // x ≠ 0} = Nat.card V - 1 := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun x : V => x = 0)).trans
    (by rw [Fintype.card_subtype_eq])

omit [Finite V] in
theorem fiber_count (nd : LinearMap.SeparatingLeft B) (x : V) (hx : x ≠ 0)
    {m : ℕ} (hv : Nat.card V = Nat.card F * m) :
    Nat.card {y : V // B x y = 1} = m := by
  have nz : B x ≠ 0 := fun h => hx (nd x (by rw [h]; intro y; rfl))
  obtain ⟨v,e⟩ := LinearMap.surjective_iff_ne_zero.mpr nz 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := F))
  rw [← Nat.card_prod,← Nat.card_congr (splitFiber B x v e),hv]

theorem pair_count (nd : LinearMap.SeparatingLeft B)
    {m : ℕ} (hv : Nat.card V = Nat.card F * m) :
    Nat.card (Pair B) = (Nat.card V - 1) * m := by
  classical
  let := Fintype.ofFinite {x : V // x ≠ 0}
  rw [Nat.card_congr (byFirst B),Nat.card_sigma,← nonzero_count (V := V)]
  simp_rw [show ∀ x : {x : V // x ≠ 0}, Nat.card {y : V // B x.val y = 1} = m from
    fun x => fiber_count B nd x.val x.property hv]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end
end ACSP.Hurwitz.SymplecticCount
