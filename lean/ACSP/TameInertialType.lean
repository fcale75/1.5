import ACSP.GeometricConstituent

/-! # Tameness of the finite inertial type

When the Galois representation kills a subgroup of inertia, the
finite part of its Weil–Deligne representation kills that subgroup.
This uses the traces of each element and its square. -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {e : k ≃+* ℂ}
    {ρ : Γ →* GL (Fin 2) k} {τ : Γ →* GL (Fin 2) ℂ} {N : Matrix (Fin 2) (Fin 2) ℂ}

theorem InertiaFormula.finite_part (h : InertiaFormula e ρ τ N)
    (g : Γ) (fin : IsOfFinOrder (τ g)) (kill : ρ g = 1) : τ g = 1 := by
  have tr : (τ g).val.trace = 2 := by
    rw [h.trace,kill,Units.val_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,map_ofNat]
  have sq : ((τ g).val ^ 2).trace = 2 := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,h.trace,map_pow,kill,one_pow,
      Units.val_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,map_ofNat]
  have det : (τ g).val.det = 1 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [Hecke.Wild.twice_det,tr,sq]
    ring
  obtain ⟨m,pos,hm⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  apply Units.ext
  exact Hecke.Wild.finite_unipotent _ tr det pos (by rw [← Units.val_pow_eq_pow_val,hm,Units.val_one])

theorem InertiaFormula.ker_le (h : InertiaFormula e ρ τ N) (fin : Finite τ.range) :
    ρ.ker ≤ τ.ker := by
  intro g hg
  apply h.finite_part g _ (MonoidHom.mem_ker.mp hg)
  obtain ⟨n,hn,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (τ.rangeRestrict g))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val eq⟩

end
end ACSP.LocalInertia
