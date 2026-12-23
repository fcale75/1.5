import ACSP.DihedralProjectivePull
import ACSP.DihedralTranslateSquare

/-! # Matrix and translation maps on the same product -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U : PullbackSpaces B k) (d : AbelianInvariants k)
namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "J" => Fin 3 ⊕ Fin m
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Y : Type} [AddCommGroup Y] {n : ℕ}
variable {T : Type} [Group T] [IsAlgClosed k] (law : AbelianLaws d)
open scoped Matrix.Module
variable [Module O Y] (e : G.Torsion n Y) (H : G.Translations (n • R.bundle) T)

structure MatrixGeometry (e : G.Torsion n Y) (H : G.Translations (n • R.bundle) T) where
  pull : ProjectivePull (k := k) G.X U.space
  act : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) O → (G.X ⟶ G.X)
  [mon : ∀ f, IsMonHom (act f)]
  torsion : ∀ f x, e.labels (.ofAdd x) ≫ act f = e.labels (.ofAdd (f • x))
  linear : ∀ {a b : C} f (hf : B.pull f a = b), pull.over (act f) (U.pull f hf)
  theta : ∀ c, pull.over (rightTranslate (H.ext.q c)) (H.op c).toLinearMap

namespace MatrixGeometry
attribute [instance] mon
variable {G e H} (M : G.MatrixGeometry e H)

theorem square (law : AbelianLaws d) {a : C} f (hf : B.pull f a = n • R.bundle)
    (x : (J) → Y) (t : U.space a ≃ₗ[k] U.space a)
    (h : M.pull.over (rightTranslate (e.labels (.ofAdd x) ≫ M.act f)) t.toLinearMap) :
    ∃ b : T, H.ext.q b = e.labels (.ofAdd x) ∧ ∀ v,
      U.pull f hf (t v) = H.op b (U.pull f hf v) := by
  obtain ⟨b,hb⟩ := (H.image _).mp ((e.image_labels law _).mpr ⟨.ofAdd x,rfl⟩)
  have l := M.theta b
  rw [hb] at l
  obtain ⟨c,hc⟩ := M.pull.square (M.linear f hf) _ l h
  refine ⟨H.ext.scalar c * b,?_,?_⟩
  · rw [map_mul,(H.ext.exactness _).mpr ⟨c,rfl⟩,_root_.one_mul,hb]
  intro v
  rw [map_mul,LinearEquiv.mul_apply,H.scalar,hc]

omit [IsAlgClosed k] in
theorem over_translation {a : C} f (x : (J) → Y) (t : U.space a ≃ₗ[k] U.space a)
    (h : (f • x = 0 ∧ t = 1) ∨ (∃ (eq : a = n • R.bundle) (b : T),
      H.ext.q b = e.labels (.ofAdd (f • x)) ∧ (eq ▸ t) = H.op b)) :
    M.pull.over (rightTranslate (e.labels (.ofAdd x) ≫ M.act f)) t.toLinearMap := by
  rw [M.torsion]
  rcases h with ⟨hz,ht⟩ | ⟨rfl,b,hb,rfl⟩
  · rw [hz,ofAdd_zero,map_one,ht]
    exact M.pull.over_identity _
  rw [← hb]
  exact M.theta b

end MatrixGeometry
end ProductModel
end
end ACSP.Arithmetic.Dihedral
