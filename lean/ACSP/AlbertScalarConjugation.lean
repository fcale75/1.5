import ACSP.OrthogonalTorus

/-! # Scalar conjugation on Hermitian matrices over a nonassociative algebra

All identities work over a commutative ring. Only scalar factors are
reassociated, so the proof applies to octonions after any base change. -/
namespace ACSP.Cayley.Double.ScalarConjugation
open Matrix
noncomputable section

variable {R O : Type} [CommRing R] [NonAssocRing O] [Module R O]
    [IsScalarTower R O O] [SMulCommClass R O O]

def left (a : Mat R) (x : Mat O) : Mat O :=
  Matrix.of fun i j => ∑ k, a i k • x k j

def right (a : Mat R) (x : Mat O) : Mat O :=
  Matrix.of fun i j => ∑ k, a k j • x i k

def act (a : (Mat R)ˣ) (x : Mat O) : Mat O := right a.inv (left a.val x)

variable (a b : Mat R) (x y : Mat O)

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem left_mul : left (a*b) x = left a (left b x) := by
  ext i j
  simp only [left,Matrix.of_apply,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem right_mul : right (a*b) x = right b (right a x) := by
  ext i j
  simp only [right,Matrix.of_apply,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem swap : left a (right b x) = right b (left a x) := by
  ext i j
  simp only [left,right,Matrix.of_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem left_one : left (1 : Mat R) x = x := by
  ext i j
  simp [left,Matrix.one_apply,ite_smul]

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem right_one : right (1 : Mat R) x = x := by
  ext i j
  simp [right,Matrix.one_apply,ite_smul]

variable (g h : (Mat R)ˣ)
omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem act_mul : act (g*h) x = act g (act h x) := by
  rw [act,act,act,Units.val_mul,show (g*h).inv = h.inv*g.inv from rfl,left_mul,right_mul,swap]

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem act_one : act (1 : (Mat R)ˣ) x = x := by
  change right (1 : Mat R) (left (1 : Mat R) x) = _
  rw [left_one,right_one]

omit [SMulCommClass R O O] in
theorem left_product : left a x * y = left a (x*y) := by
  ext i j
  simp only [left,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,smul_mul_assoc,Finset.smul_sum]
  rw [Finset.sum_comm]

omit [IsScalarTower R O O] in
theorem right_product : x * right a y = right a (x*y) := by
  ext i j
  simp only [right,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum,mul_smul_comm,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem middle_product : right a x * y = x * left a y := by
  ext i j
  simp only [left,right,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,smul_mul_assoc,
    Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]

theorem product : act g x * act g y = act g (x*y) := by
  unfold act
  rw [right_product,middle_product,← left_mul,g.inv_val,left_one,left_product]

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem act_add : act g (x+y) = act g x + act g y := by
  ext i j
  simp [act,left,right,smul_add,Finset.sum_add_distrib]

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem act_smul (r : R) : act g (r • x) = r • act g x := by
  ext i j
  simp only [act,left,right,Matrix.of_apply,Matrix.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [smul_comm (g.val i l) r,smul_comm (g.inv k j) r]

variable [StarRing O]
def symmetric (w : Fin 3 → R) (x : Mat O) : Prop :=
  ∀ i j, w i • x i j = w j • star (x j i)

def isometry (w : Fin 3 → R) (g : (Mat R)ˣ) : Prop :=
  ∀ i j, w i * g.val i j = w j * g.inv j i

omit [IsScalarTower R O O] [SMulCommClass R O O] in
theorem preserve (law : ∀ (r : R) (z : O), star (r • z) = r • star z)
    {w : Fin 3 → R} (hg : isometry w g) (hx : symmetric w x) :
    symmetric w (act g x) := by
  intro i j
  simp only [act,right,left,Matrix.of_apply,Finset.smul_sum,star_sum,law]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm (w i),← mul_smul (w i),hg i l,mul_comm (w l),mul_smul (g.inv l i),hx l k,
    smul_comm (w j),← mul_smul (w j),hg j k,mul_comm (w k),mul_smul (g.inv k j)]
  exact smul_comm _ _ _

end
end ACSP.Cayley.Double.ScalarConjugation
