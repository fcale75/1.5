import ACSP.CompositionPair
import Mathlib.Tactic.Abel

/-! # The Cayley–Dickson product with parameter minus one -/
namespace ACSP.Cayley
open scoped Quaternion
def Octonion (F : Type) [Field F] := ℍ[F] × ℍ[F]
end ACSP.Cayley

namespace ACSP.Cayley.Octonion
open scoped Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "P" => ℍ[F] × ℍ[F]

def pair (x : Octonion F) : P := x

def product (x y : P) : P :=
  (x.1*y.1 - star y.2*x.2,y.2*x.1 + x.2*star y.1)

def conj (x : P) : P := (star x.1,-x.2)

theorem product_add (x y z : P) : product x (y+z) = product x y + product x z := by
  apply Prod.ext <;> simp [product,mul_add,add_mul] <;> abel

theorem add_product (x y z : P) : product (x+y) z = product x z + product y z := by
  apply Prod.ext <;> simp [product,mul_add,add_mul] <;> abel

theorem conj_product (x y : P) : conj (product x y) = product (conj y) (conj x) := by
  apply Prod.ext <;> simp [product,conj]

scoped instance ring : NonAssocRing (Octonion F) where
  __ := (inferInstance : AddCommGroup (P))
  mul := product
  one := (1,0)
  left_distrib := product_add
  right_distrib := add_product
  zero_mul x := show product (0 : P) x = (0 : P) by simp [product]
  mul_zero x := show product x (0 : P) = (0 : P) by simp [product]
  one_mul x := show product (1,0) x = pair x by simp [product]; rfl
  mul_one x := show product x (1,0) = pair x by simp [product]; rfl

scoped instance involution : StarRing (Octonion F) where
  star := conj
  star_involutive x := show conj (conj x) = pair x by simp [conj]; rfl
  star_mul := conj_product
  star_add x y := show conj (pair x + pair y) = conj (pair x) + conj (pair y) by simp [conj,add_comm]

scoped instance module : Module F (Octonion F) := inferInstanceAs (Module F (P))

theorem scalar (c : F) (x : Octonion F) : star (c • x) = c • star x := by
  change conj (c • pair x) = c • conj (pair x)
  simp [conj]

scoped instance tower : IsScalarTower F (Octonion F) (Octonion F) where
  smul_assoc c x y := by
    change product (c • pair x) (pair y) = c • product (pair x) (pair y)
    simp [product,smul_sub,smul_add]

scoped instance comm : SMulCommClass F (Octonion F) (Octonion F) where
  smul_comm c x y := by
    change c • product (pair x) (pair y) = product (pair x) (c • pair y)
    simp [product,smul_sub,smul_add]

end
end ACSP.Cayley.Octonion
