import ACSP.DihedralTranslationLabels

/-! # Commuting squares without a choice of scalar on each translation

For arbitrary maps, the bundle isomorphisms covering a fixed map
differ by a constant. The horizontal arrows need no rigidification.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {k C : Type} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] (V : C → Type)
    [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]

structure ProjectivePull (X : Over (Spec (CommRingCat.of k))) (V : C → Type)
    [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] where
  over : ∀ {a b : C}, (X ⟶ X) → (V a →ₗ[k] V b) → Prop
  identity : ∀ a : C, over (𝟙 X) (LinearMap.id : V a →ₗ[k] V a)
  comp : ∀ {a b c : C} {f g : X ⟶ X} {s : V a →ₗ[k] V b} {t : V b →ₗ[k] V c},
    over f s → over g t → over (g ≫ f) (t.comp s)
  scalar : ∀ {a b : C} {f : X ⟶ X} {s t : V a →ₗ[k] V b},
    over f s → over f t → ∃ u : kˣ, ∀ x, s x = u.val • t x

namespace ProjectivePull
variable {V} (P : ProjectivePull (k := k) X V)
    {a b : C} {f : X ⟶ X} [IsMonHom f] {s : V a →ₗ[k] V b}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem square (h : P.over f s) (z : pt ⟶ X)
    {g : V a ≃ₗ[k] V a} {l : V b ≃ₗ[k] V b}
    (source : P.over (rightTranslate z) l.toLinearMap)
    (target : P.over (rightTranslate (z ≫ f)) g.toLinearMap) :
    ∃ c : kˣ, ∀ v, s (g v) = c.val • l (s v) := by
  have left := P.comp target h
  have right := P.comp h source
  rw [translate_natural] at right
  exact P.scalar left right

theorem over_identity (a : C) : P.over (rightTranslate 1) (1 : V a ≃ₗ[k] V a).toLinearMap := by
  rw [translate_one]
  exact P.identity a

end ProjectivePull
end
end ACSP.Arithmetic.Dihedral
