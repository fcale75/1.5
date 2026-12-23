import ACSP.EvaluationComparison

/-! # Pullback on H¹ of the structure sheaf of the square of an elliptic curve

Use the two projections as the Künneth basis. The map along (a,b)
is restriction along t ↦ ([a]t,[b]t). Only functoriality for the
two projections and addition is needed to determine all these maps.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k : Type} [Field k]

structure SquarePullback (k : Type) [Field k] where
  scalar : ℤ → k
  unit : scalar 1 = 1
  zero : scalar 0 = 0
  along : ℤ → ℤ → (k × k) →ₗ[k] k
  first : ∀ a b, along a b (1,0) = scalar a
  second : ∀ a b, along a b (0,1) = scalar b
  addition : k × k
  compose : ∀ a b, along a b addition = scalar (a+b)

namespace SquarePullback
variable (P : SquarePullback k)

theorem split (a b : ℤ) (w : k × k) :
    P.along a b w = w.1 * P.scalar a + w.2 * P.scalar b := by
  have h : w = w.1 • ((1,0) : k × k) + w.2 • ((0,1) : k × k) := by
    ext <;> simp
  calc
    _ = P.along a b (w.1 • ((1,0) : k × k) + w.2 • ((0,1) : k × k)) :=
      congrArg (P.along a b) h
    _ = _ := by rw [map_add,map_smul,map_smul,P.first,P.second]; rfl

theorem primitive : P.addition = (1,1) := by
  have h := P.compose 1 0
  have g := P.compose 0 1
  rw [P.split,add_zero,P.unit,P.zero,mul_zero,add_zero,mul_one] at h
  rw [P.split,zero_add,P.unit,P.zero,mul_zero,zero_add,mul_one] at g
  exact Prod.ext h g

theorem scalar_eq (a : ℤ) : P.scalar a = (a : k) := by
  have add (x y : ℤ) : P.scalar (x+y) = P.scalar x + P.scalar y := by
    rw [← P.compose,P.primitive,P.split]
    simp
  let f : ℤ →+ k := ⟨⟨P.scalar,P.zero⟩,add⟩
  change f a = _
  have h : f 1 = 1 := P.unit
  have e := map_zsmul f a (1 : ℤ)
  rw [h,zsmul_eq_mul,Int.cast_id,mul_one,zsmul_eq_mul,mul_one] at e
  exact e

/-- Rows specify a map of elliptic surfaces. Restrict its pullback
to the two coordinate axes. -/
def pull (u v : ℤ × ℤ) (w : k × k) : k × k :=
  (P.along u.1 v.1 w,P.along u.2 v.2 w)

theorem reflection (w : k × k) :
    P.pull (1,0) (0,-1) w = (w.1,-w.2) := by
  simp [pull,P.split,P.scalar_eq]

theorem inverse_shear (w : k × k) :
    P.pull (1,2) (0,1) w = (w.1,w.2 + 2*w.1) := by
  simp [pull,P.split,P.scalar_eq,add_comm,mul_comm]

end SquarePullback
end
end ACSP.Arithmetic.Dihedral
