import ACSP.SymplecticLevel

/-! # Transport of the symplectic group under a topological field isomorphism -/
namespace ACSP.Sp
open Matrix
noncomputable section
variable (I : Type) [Fintype I] [DecidableEq I] {K L : Type} [Field K] [Field L]
    [TopologicalSpace K] [TopologicalSpace L]

def fieldTransport (f : K ≃+* L) (ct : Continuous f) (ci : Continuous f.symm) :
    GroupSp I K ≃ₜ* GroupSp I L where
  toFun x := ⟨x.val.map f,SymplecticGroup.map_mem x.property f⟩
  invFun y := ⟨y.val.map f.symm,SymplecticGroup.map_mem y.property f.symm⟩
  left_inv x := Subtype.ext (Matrix.ext fun i j => f.symm_apply_apply (x.val i j))
  right_inv y := Subtype.ext (Matrix.ext fun i j => f.apply_symm_apply (y.val i j))
  map_mul' x y := by
    apply Subtype.ext
    change (x.val * y.val).map f = x.val.map f * y.val.map f
    rw [Matrix.map_mul]
  continuous_toFun := (continuous_matrix fun i j =>
    ct.comp (continuous_subtype_val.matrix_elem i j)).subtype_mk _
  continuous_invFun := (continuous_matrix fun i j =>
    ci.comp (continuous_subtype_val.matrix_elem i j)).subtype_mk _

end
end ACSP.Sp
