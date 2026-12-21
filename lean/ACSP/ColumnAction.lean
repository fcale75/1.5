import ACSP.SpecialSubgroup

/-!
# Matrices over a commutative subalgebra of a quaternion algebra

For a left quaternionic basis an element of SL₃(K) acts by its
columns. The entries in K commute with one another. They need not
commute with every quaternion.
-/
namespace ACSP.Hermitian.Form
open Matrix Module
noncomputable section

variable {K D V : Type*} [CommRing K] [Ring D] [AddCommGroup V] [Module D V]
    (ι : K →+* D) (b : Basis (Fin 3) D V)

def columnsMap (M : SpecialLinearGroup (Fin 3) K) : V →ₗ[D] V :=
  b.constr ℤ (combine ι b M.val)

theorem columns_basis (M : SpecialLinearGroup (Fin 3) K) (j : Fin 3) :
    columnsMap ι b M (b j) = combine ι b M.val j :=
  b.constr_basis _ _ _

theorem coordinate (M : SpecialLinearGroup (Fin 3) K) (i j : Fin 3) :
    b.equivFun (columnsMap ι b M (b j)) i = ι (M.val i j) := by
  rw [columns_basis]
  have h : combine ι b M.val j = b.equivFun.symm (fun a => ι (M.val a j)) :=
    (b.equivFun_symm_apply _).symm
  rw [h,LinearEquiv.apply_symm_apply]

theorem columns_mul (M N : SpecialLinearGroup (Fin 3) K) :
    (columnsMap ι b M).comp (columnsMap ι b N) = columnsMap ι b (M*N) := by
  apply b.ext
  intro j
  rw [LinearMap.comp_apply,columns_basis,columns_basis,SpecialLinearGroup.coe_mul,← combine_mul]
  simp only [combine,map_sum,map_smul,columns_basis]

theorem columns_one : columnsMap ι b 1 = LinearMap.id := by
  apply b.ext
  intro j
  rw [columns_basis,SpecialLinearGroup.coe_one,combine_one,LinearMap.id_apply]

def columnAction : SpecialLinearGroup (Fin 3) K →* (V ≃ₗ[D] V) where
  toFun M := LinearEquiv.ofLinearMap (columnsMap ι b M) (columnsMap ι b M⁻¹)
    (by rw [columns_mul,mul_inv_cancel,columns_one]) (by rw [columns_mul,inv_mul_cancel,columns_one])
  map_one' := LinearEquiv.toLinearMap_injective (columns_one ι b)
  map_mul' M N := LinearEquiv.toLinearMap_injective (columns_mul ι b M N).symm

theorem columnAction_apply (M : SpecialLinearGroup (Fin 3) K) (j : Fin 3) :
    columnAction ι b M (b j) = combine ι b M.val j :=
  columns_basis ι b M j

theorem columnAction_injective (inj : Function.Injective ι) :
    Function.Injective (columnAction ι b) := by
  intro M N h
  apply Subtype.ext
  ext i j
  apply inj
  rw [← coordinate ι b,← coordinate ι b]
  exact congrArg (fun f : V ≃ₗ[D] V => b.equivFun (f (b j)) i) h

variable [StarRing D] (H : Form D V)

theorem special_iff (g : H.group) :
    g ∈ H.special ι b ↔ ∃ M, g.val = columnAction ι b M := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M,LinearEquiv.toLinearMap_injective (b.ext ?_)⟩
    exact fun j => (h j).trans (columnAction_apply ι b M j).symm
  rintro ⟨M,h⟩
  exact ⟨M,fun j => by rw [h,columnAction_apply]⟩

end
end ACSP.Hermitian.Form
