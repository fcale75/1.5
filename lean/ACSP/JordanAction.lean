import ACSP.ReflectionPower

/-!
# Point reflections in a Jordan algebra

Use the symmetry X = 2x - 1 associated with the point x. The
reflection is 2 L_X² - 1. The only facts needed for the local
root argument are equivariance of this operator and agreement with
conjugation on the quaternionic subalgebra.
-/
namespace ACSP.Cayley
open Filter Topology LocalPower
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G]

/-- The ambient matrix product, the Jordan product and the group action.
In the matrix model the projection takes the Hermitian part. -/
structure Action (K E J G : Type) [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] where
  mat : Product K E
  jordan : Product K J
  incl : J →L[K] E
  proj : E →L[K] J
  left : ∀ y, proj (incl y) = y
  one : incl jordan.one = mat.one
  square : ∀ y, incl (jordan.mul y y) = mat.mul (incl y) (incl y)
  act : G →* J ≃ₗ[K] J
  preserve : ∀ g y z, act g (jordan.mul y z) = jordan.mul (act g y) (act g z)
  topology : IsInducing (fun g y => act g y)

namespace Action
variable (D : Action K E J G)

def reflect (X y : J) :=
  D.jordan.mul X (D.jordan.mul X y) + D.jordan.mul X (D.jordan.mul X y) - y

def formula (z : E) : J → J := D.reflect (D.proj z)

def operator (g : G) : J → J := D.act g

theorem point_formula (x y : J) :
    D.reflect (x + x - D.jordan.one) y =
      y - (8 : ℕ) • D.jordan.mul x (y - D.jordan.mul x y) := by
  simp only [reflect,map_sub,map_add,sub_apply,
    add_apply,D.jordan.one_mul]
  abel

theorem continuous_formula : Continuous D.formula := by
  apply continuous_pi
  intro y
  have c := D.jordan.mul.continuous.comp D.proj.continuous
  have t := c.clm_apply (c.clm_apply (continuous_const (y := y)))
  exact (t.add t).sub continuous_const

theorem equivariant (g : G) (X y : J) :
    D.act g (D.reflect X y) = D.reflect (D.act g X) (D.act g y) := by
  rw [reflect,map_sub,map_add,D.preserve,D.preserve,reflect]

theorem fixed_one (g : G) : D.act g D.jordan.one = D.jordan.one := by
  obtain ⟨y,hy⟩ := (D.act g).surjective D.jordan.one
  have h := D.preserve g D.jordan.one y
  rw [D.jordan.one_mul,hy,D.jordan.mul_one] at h
  exact h.symm

variable {D} {X : J} {S : G}

theorem conjugate (base : D.reflect X = D.operator S) (g : G) :
    D.formula (D.incl (D.act g X)) = D.operator (g * S * g⁻¹) := by
  funext y
  rw [formula,D.left,operator,map_mul,map_mul,map_inv,LinearEquiv.mul_apply,
    LinearEquiv.mul_apply,← show D.reflect X ((D.act g)⁻¹ y) = D.act S ((D.act g)⁻¹ y)
      from congrFun base _,D.equivariant,← LinearEquiv.mul_apply,mul_inv_cancel]
  rfl

theorem image_square (sq : D.jordan.mul X X = D.jordan.one) (g : G) :
    D.mat.mul (D.incl (D.act g X)) (D.incl (D.act g X)) = D.mat.one := by
  rw [← D.square,← D.preserve,sq,D.fixed_one,D.one]

end Action
end
end ACSP.Cayley
