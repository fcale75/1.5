import ACSP.OrderModuloSquares

/-! # The number of unit square classes from Dirichlet's theorem -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField NumberField.Units
variable (K : Type) [Field K] [NumberField K]

private theorem roots : modSquares (torsion K) = 2 := by
  rw [modSquares_finite]
  let f := (powMonoidHom 2 : torsion K →* torsion K)
  have minus : (-1 : (𝓞 K)ˣ) ∈ torsion K := by
    rw [mem_torsion]
    intro w
    simp [InfinitePlace.coe_apply]
  let a : torsion K := ⟨-1,minus⟩
  have ha : a ∈ f.ker := by
    change a^2 = 1
    rw [sq]
    exact Subtype.ext (Units.ext (show (-1:𝓞 K)*(-1) = 1 by simp))
  apply (Nat.card_eq_two_iff' (1 : f.ker)).mpr
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · intro h
    have z := congrArg (fun x : f.ker => x.val.val.val) h
    change (-1 : 𝓞 K) = 1 at z
    norm_num at z
  intro x hx
  have eq : x.val.val.val^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg (fun u : torsion K => u.val.val) (show x.val^2 = 1 from x.property)
  rcases sq_eq_one_iff.mp eq with h|h
  · exact (hx (Subtype.ext (Subtype.ext (Units.ext h)))).elim
  exact Subtype.ext (Subtype.ext (Units.ext h))

def unitProduct : torsion K × Multiplicative (Fin (rank K) → ℤ) ≃* (𝓞 K)ˣ := by
  let f : torsion K × Multiplicative (Fin (rank K) → ℤ) →* (𝓞 K)ˣ :=
    { toFun := fun x => x.1.val * ∏ i, fundSystem K i ^ x.2.toAdd i
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,toAdd_mul,Pi.add_apply,
          zpow_add,Finset.prod_mul_distrib]
        ac_rfl }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have e : (x.1,x.2.toAdd) = (y.1,y.2.toAdd) :=
      (exist_unique_eq_mul_prod K (f x)).unique rfl h
    exact Prod.ext (congrArg Prod.fst e) (Multiplicative.toAdd.injective (congrArg Prod.snd e))
  intro x
  obtain ⟨⟨ζ,v⟩,e,_⟩ := exist_unique_eq_mul_prod K x
  exact ⟨(ζ,Multiplicative.ofAdd v),e.symm⟩

theorem unit_square_order :
    modSquares (𝓞 K)ˣ = 2 ^ Nat.card (InfinitePlace K) := by
  rw [← modSquares_congr (unitProduct K),modSquares_prod,roots,modSquares_lattice,
    Nat.card_fin,← pow_succ',Nat.card_eq_fintype_card]
  unfold rank
  rw [Nat.sub_add_cancel Fintype.card_pos]

end
end ACSP.SquareClasses

