import ACSP.SymplecticRowsRing

/-!
# Every quaternionic isometry acts symplectically on a single row

The matrix with both rows equal to (a,0) or (0,a) replaces both
rows by a times the chosen row. Commuting with these matrices
forces a quaternion-linear map to act by one linear map on both rows.
-/
namespace ACSP.Hermitian.ScalarPoints.RowModel
open Matrix
open scoped Matrix
noncomputable section
variable {P D V I : Type*} [CommRing P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V}
    (R : RowModel H P I)

def twice (v : Vec I P) : V := R.rows.symm (fun _ => v)

theorem twice_row (v : Vec I P) (i : Fin 2) : R.rows (R.twice v) i = v :=
  congrFun (R.rows.apply_symm_apply _) i

def select (i : Fin 2) (a : P) : D :=
  R.δ.symm (Matrix.of fun _ j => if j = i then a else 0)

theorem select_row (x : V) (i j : Fin 2) (a : P) :
    R.rows (R.select i a • x) j = a • R.rows x i := by
  rw [R.scalar,select,R.δ.apply_symm_apply]
  simp [ite_smul]

theorem select_eq (x : V) (i : Fin 2) (a : P) :
    R.select i a • x = R.twice (a • R.rows x i) := by
  apply R.rows.injective
  funext j
  rw [select_row,twice_row]

def descend (g : H.group) : Vec I P →ₗ[P] Vec I P where
  toFun v := R.rows (g.val (R.twice v)) 0
  map_add' x y := by
    have e : R.twice (x+y) = R.twice x + R.twice y := by
      apply R.rows.injective
      ext j : 1
      rw [twice_row,map_add,Pi.add_apply,twice_row,twice_row]
    rw [e,map_add,map_add,Pi.add_apply]
  map_smul' a x := by
    have e := R.select_eq (R.twice x) 0 a
    rw [R.twice_row] at e
    rw [← e,map_smul,select_row,RingHom.id_apply]

theorem descend_row (g : H.group) (x : V) (i : Fin 2) :
    R.descend g (R.rows x i) = R.rows (g.val x) i := by
  have e := R.select_eq x i 1
  rw [one_smul] at e
  change R.rows (g.val (R.twice _)) 0 = _
  rw [← e,map_smul,select_row,one_smul]

theorem descend_preserves (g : H.group) (x y : Vec I P) :
    form (R.descend g x) (R.descend g y) = form x y := by
  have h := (R.pairing _ _ _ _).mp (g.property (R.twice x) (R.twice y)) 0 0
  rw [twice_row,twice_row] at h
  exact h

theorem symplectic_of_preserves (f : Vec I P →ₗ[P] Vec I P)
    (h : ∀ x y, form (f x) (f y) = form x y) :
    LinearMap.toMatrix' f ∈ symplecticGroup I P := by
  let A := LinearMap.toMatrix' f
  apply SymplecticGroup.mem_iff'.mpr
  have e (x y : Vec I P) : x ⬝ᵥ (Aᵀ * J I P * A) *ᵥ y = x ⬝ᵥ J I P *ᵥ y := by
    have q : form (A *ᵥ x) (A *ᵥ y) = form x y := by
      unfold A
      rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,h]
    unfold form at q
    rw [← vecMul_transpose,dotProduct_mulVec (x ᵥ* Aᵀ),← dotProduct_mulVec,
      ← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec] at q
    exact q
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  simpa only [dotProduct,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] using e (Pi.single i 1) (Pi.single j 1)

theorem surjective : Function.Surjective R.action := by
  intro g
  refine ⟨⟨_,symplectic_of_preserves _ (R.descend_preserves g)⟩,Subtype.ext ?_⟩
  apply LinearEquiv.ext
  intro x
  apply R.rows.injective
  funext i
  rw [action_rows]
  exact (LinearMap.toMatrix'_mulVec _ _).trans (R.descend_row g x i)

def equiv : GroupSp I P ≃* H.group := MulEquiv.ofBijective R.action ⟨R.injective,R.surjective⟩

end
end ACSP.Hermitian.ScalarPoints.RowModel

