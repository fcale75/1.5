import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # The affine quotient and the graphs of the action -/
namespace ACSP.FreeAction
open scoped TensorProduct
noncomputable section
variable {B G : Type} [CommRing B] [Group G] (ρ : G →* (B ≃+* B))
set_option maxHeartbeats 1300000

def fixed : Subring B where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' _ := map_one _
  mul_mem' {x y} hx hy g := by rw [map_mul,hx g,hy g]
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add,hx g,hy g]
  neg_mem' {x} hx g := by rw [map_neg,hx g]

/-- No nonidentity element stabilizes a point with values in any field. -/
def free : Prop := ∀ (K : Type) [Field K] (v : B →+* K) (g h : G),
    (∀ x, v (ρ g x) = v (ρ h x)) → g = h

local notation "A" => (fixed ρ : Type)

def act (g : G) : B →ₐ[A] B :=
  { (ρ g).toRingHom with commutes' := fun x => x.property g }

def graph (g : G) : B ⊗[A] B →ₐ[B] B :=
  AlgHom.liftEquiv A B B B (act ρ g)

theorem graph_eval (g : G) (x y : B) :
    graph ρ g (x ⊗ₜ[A] y) = x * ρ g y := rfl

def components : B ⊗[A] B →ₐ[B] (G → B) := AlgHom.pi (graph ρ)

theorem components_eval (x y : B) (g : G) :
    components ρ (x ⊗ₜ[A] y) g = x * ρ g y := graph_eval _ _ _ _

end
end ACSP.FreeAction
