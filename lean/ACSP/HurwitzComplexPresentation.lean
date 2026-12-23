import ACSP.HurwitzTriangleLift
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Presentation from the cusp complex

Let π be the homomorphism from the presented group P to the arithmetic
group G. Lifting a path gives a coordinate in P for every element of G.
The coordinate changes by right multiplication for the stabilizer and
the involution, hence for every element of P. This proves injectivity
directly, without using the fundamental group of an amalgam.
-/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V G P : Type} [Group P] [Group G]

namespace Frames
variable {U E : V → V → Prop} (X : Frames G P V U)

structure Comparison (π : P →* G) : Prop where
  vertex : ∀ g, X.o g = X.o 1 → π (X.lift g) = g
  edge : π X.W = X.w
  generate : ∀ S : Subgroup P, X.W ∈ S →
    (∀ g, X.o g = X.o 1 → X.lift g ∈ S) → ∀ y, y ∈ S

variable {π : P →* G} (k : X.Comparison π)
include k

theorem onto_group (conn : Connected U) : Function.Surjective π := by
  let S := fun p => ∃ y, X.o (π y) = p
  have lift (g : G) (e : S (X.o g)) : ∃ y, π y = g := by
    obtain ⟨y,hy⟩ := e
    refine ⟨y * X.change (π y) g,?_⟩
    rw [map_mul,change,k.vertex _ ((X.same _ _).mp hy),mul_inv_cancel_left]
  have step : ∀ p q, U p q → S p → S q := by
    intro p q pq hp
    obtain ⟨g,rfl,rfl⟩ := (X.edges _ _).mp pq
    obtain ⟨y,rfl⟩ := lift g hp
    exact ⟨y * X.W, by rw [map_mul,k.edge]⟩
  intro g
  exact lift g (conn S step (X.o (π 1)) _ ⟨1,rfl⟩)

omit k in
def coordinate (F : V → P) (g : G) := F (X.o g) * X.offset g

omit k in
def compatible (π : P →* G) (F : V → P) : Subgroup P where
  carrier := {y | ∀ g, X.coordinate F (g * π y) = X.coordinate F g * y}
  one_mem' := by intro g; rw [map_one,mul_one,mul_one]
  mul_mem' := by
    intro a b ha hb g
    rw [map_mul,← mul_assoc,hb,ha,mul_assoc]
  inv_mem' := by
    intro a ha g
    have e := ha (g * π a⁻¹)
    rw [map_inv,inv_mul_cancel_right] at e
    rw [map_inv,e,mul_inv_cancel_right]

theorem faithful (triv : Trivializes U P) (flat : Flat U X.label) : Function.Injective π := by
  obtain ⟨F,hF⟩ := triv X.label flat
  have w : X.W ∈ X.compatible π F := by
    intro g
    have e := hF _ _ (X.unit_edge g)
    rw [X.edge_formula] at e
    rw [k.edge,coordinate,coordinate,show F (X.o (g*X.w)) =
        F (X.o g) * (X.offset g * X.W * (X.offset (g*X.w))⁻¹) by rw [e]; group]
    group
  have v : ∀ a, X.o a = X.o 1 → X.lift a ∈ X.compatible π F := by
    intro a ha g
    rw [k.vertex _ ha,coordinate,coordinate,X.offset_mul _ _ ha,X.fixes _ _ ha,mul_assoc]
  have all (y : P) : X.coordinate F (1 * π y) = X.coordinate F 1 * y :=
    k.generate (X.compatible π F) w v y 1
  intro a b e
  exact mul_left_cancel (calc
    X.coordinate F 1 * a = X.coordinate F (1 * π a) := (all a).symm
    _ = X.coordinate F 1 * b := by rw [e,all])

theorem bijective {t : G} (tri : X.Triangles t)
    (symm : ∀ {p q}, E p q → E q p) (neighbours : Neighbours E U)
    (connected : Connected E) (trivializes : Trivializes E P) : Function.Bijective π :=
  ⟨X.faithful k (neighbours.trivializes symm trivializes) (X.flat tri),
   X.onto_group k (neighbours.connected connected)⟩

end Frames

end
end ACSP.Hurwitz.Complex
