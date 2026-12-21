import ACSP.OrderModuloSquares

/-! # A nontrivial integral valuation contributes a factor of two -/
namespace ACSP.SquareClasses
noncomputable section

variable {G : Type} [CommGroup G]

theorem cyclic_step (v : G →* Multiplicative ℤ) (nonzero : ∃ x, v x ≠ 1) :
    modSquares G = modSquares v.ker * 2 := by
  obtain ⟨g,gen⟩ := exists_zpow_surjective v.range
  obtain ⟨π,e⟩ := g.property
  have all (x : G) : ∃ n : ℤ, v π ^ n = v x := by
    obtain ⟨n,h⟩ := gen (v.rangeRestrict x)
    rw [e]
    exact ⟨n,congrArg Subtype.val h⟩
  have nz : (v π).toAdd ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := nonzero
    obtain ⟨n,hn⟩ := all x
    have hp : v π = 1 := Multiplicative.toAdd.injective h
    exact hx (by rw [← hn,hp,one_zpow])
  let f : v.ker × Multiplicative ℤ →* G :=
    { toFun := fun x => x.1.val * π ^ x.2.toAdd
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,toAdd_mul,zpow_add]
        ac_rfl }
  have inj : Function.Injective f := by
    rintro ⟨x,m⟩ ⟨y,n⟩ h
    change x.val * π ^ m.toAdd = y.val * π ^ n.toAdd at h
    have a := congrArg v h
    rw [map_mul,map_mul,map_zpow,map_zpow,MonoidHom.mem_ker.mp x.property,
      MonoidHom.mem_ker.mp y.property,one_mul,one_mul] at a
    have b := congrArg Multiplicative.toAdd a
    rw [toAdd_zpow,toAdd_zpow,smul_eq_mul,smul_eq_mul] at b
    have eq : m = n := Multiplicative.toAdd.injective (mul_right_cancel₀ nz b)
    subst n
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨n,h⟩ := all x
    have hmem : x / π^n ∈ v.ker := by
      rw [MonoidHom.mem_ker,map_div,map_zpow,h,div_self']
    exact ⟨(⟨_,hmem⟩,Multiplicative.ofAdd n),div_mul_cancel _ _⟩
  let e₁ : Multiplicative (Unit → ℤ) ≃* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd ())
      invFun := fun n => Multiplicative.ofAdd (fun _ => n.toAdd)
      left_inv := fun x => Multiplicative.toAdd.injective (funext fun _ => rfl)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [← modSquares_congr (MulEquiv.ofBijective f ⟨inj,onto⟩),modSquares_prod,
    ← modSquares_congr e₁,modSquares_lattice]
  simp

end
end ACSP.SquareClasses

