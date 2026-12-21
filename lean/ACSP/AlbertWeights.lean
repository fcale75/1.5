import ACSP.AlbertLaurent

/-! # Generation by the two directions of contraction for the Albert rotation -/
namespace ACSP.Cayley.Double
open Matrix Hermitian Detection Topology
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
open Detection.WeightGroups hiding weights
variable {K : Type} [NontriviallyNormedField K]

variable {O : Type} [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [FiniteDimensional K O]
    {d : Kˣ} {S : ScalarStar K O} {r : K} (h : r^2 = -(d:K))
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S


theorem rotation_expansion (τ : Kˣ →* G) (eq : ∀ u, IsRotation d (circle h u) (τ u)) (x : J) :
    Expansion (fun u => (τ u).val x) := by
  let a := fun u : Kˣ => rot (d:K) (rotA u) (rotB r u)
  let b := fun u : Kˣ => rot (d:K) (rotA u) (-rotB r u)
  have ha := regular_rot (d:K) (regular_rotB r)
  have hb := regular_rot (d:K) ((regular K).neg_mem (regular_rotB r))
  have e := (scalar_expansion a b ha hb x.val).linear (retract d S).toLinearMap
  have formula (u : Kˣ) : (retract d S).toLinearMap (scalarProduct (a u) (b u) x.val) =
      (τ u).val x := by
    rw [← show ((τ u).val x).val = scalarProduct (a u) (b u) x.val from eq u x]
    exact retract_val _
  rwa [funext formula] at e

variable [TopologicalSpace (automorphisms (weights d) S)]

theorem rotation_curves [IsUltrametricDist K]
    (top : IsInducing (fun g : G => fun x : J => (g.val x).val))
    (normal : CentralOrFull G)
    (τ : Kˣ →* G) (eq : ∀ u, IsRotation d (circle h u) (τ u)) :
    Nonempty (RootGroups τ) := by
  let A := (automorphisms (weights d) S).subtype
  obtain ⟨b,w,hw⟩ := WeightGroups.weights (A.comp τ) (rotation_expansion h τ eq)
  let D : WeightGroups.Grading τ (Fin (Module.finrank K J)) J :=
    { act := A
      inj := Subtype.val_injective
      top := albert_topology top
      mul := jordanMap d S
      preserve := fun g x y => by
        change g.val (jordanLeft x y) = jordanLeft (g.val x) (g.val y)
        rw [left_apply,left_apply,preserve]
      full := fun f hf => by
        refine ⟨⟨f,fun x => ?_⟩,rfl⟩
        have e := hf x x
        change f (jordanLeft x x) = jordanLeft (f x) (f x) at e
        rwa [left_apply,left_apply,jordan_self,jordan_self] at e
      b := b
      w := w
      eigen := hw }
  exact D.generation normal

end
end ACSP.Cayley.Double
