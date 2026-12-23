import ACSP.HurwitzScaleAdeles

/-! # A quaternion-linear automorphism acts by one linear automorphism on both rows -/
namespace ACSP.Hermitian.RowModel
open Matrix Sp
open scoped Matrix
noncomputable section
variable {P D V I : Type*} [Field P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V}
    (R : RowModel H P I) (T : V ≃ₗ[D] V)

def onRow (x : Vec I P) := R.rows (T (R.twice x)) 0

theorem onRow_apply (x : V) (i : Fin 2) :
    R.onRow T (R.rows x i) = R.rows (T x) i := by
  have e := R.select_eq x i 1
  rw [one_smul] at e
  rw [onRow,← e,map_smul,select_row,one_smul]

theorem onRow_twice (x : Vec I P) :
    R.twice (R.onRow T x) = T (R.twice x) := by
  apply R.rows.injective
  funext i
  rw [twice_row,← R.onRow_apply T (R.twice x) i,twice_row]

def rowEquiv : Vec I P ≃ₗ[P] Vec I P where
  toFun := R.onRow T
  invFun := R.onRow T.symm
  left_inv x := by
    change R.rows (T.symm (R.twice (R.onRow T x))) 0 = x
    rw [onRow_twice,T.symm_apply_apply,twice_row]
  right_inv x := by
    change R.rows (T (R.twice (R.onRow T.symm x))) 0 = x
    rw [onRow_twice,T.apply_symm_apply,twice_row]
  map_add' x y := by
    have e : R.twice (x+y) = R.twice x + R.twice y := by
      apply R.rows.injective
      funext i
      rw [twice_row,map_add,Pi.add_apply,twice_row,twice_row]
    rw [onRow,e,map_add,map_add,Pi.add_apply]
    rfl
  map_smul' a x := by
    have e := R.select_eq (R.twice x) 0 a
    rw [R.twice_row] at e
    rw [onRow,← e,map_smul,select_row,RingHom.id_apply]
    rfl

theorem intertwines_rows (g h : GroupSp I P)
    (e : ∀ x, (R.equiv h).val (T x) = T ((R.equiv g).val x)) (x : Vec I P) :
    R.rowEquiv T (act g x) = act h (R.rowEquiv T x) := by
  have t := congrArg (fun v => R.rows v 0) (e (R.twice x))
  change R.rows ((R.action h).val _) 0 = R.rows (T ((R.action g).val _)) 0 at t
  rw [← R.onRow_apply T,action_rows,action_rows,twice_row] at t
  exact t.symm

end
end ACSP.Hermitian.RowModel
