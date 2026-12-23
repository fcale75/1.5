import ACSP.DihedralGeometricMaps

/-! # Perfection on the translation stabilizer of order prime to the characteristic

The input concerns the bundle group of an arbitrary abelian variety.
It is independent of the action on cohomology. We check its stabilizer
hypothesis on the product by testing translation in each coordinate.
-/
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

/-- The point version of theta duality when the geometric stabilizer
is the full n-torsion for n invertible in the ground field. -/
def pointPerfection (k : Type) [Field k] [IsAlgClosed k] : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] (L : X.left.Modules),
    locallyFreeOne L →
    ∀ (M : Motions X.hom (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)),
    (∀ z, M.move z = (rightTranslate z).left) →
    ∀ n : ℕ, (n : k) ≠ 0 →
    (∀ z, Nonempty ((Scheme.Modules.pullback (M.move z)).obj L ≅ L) ↔ z^n = 1) →
    ∀ t : Motions.Pair M L, (∀ u, Commute t u) → t.x = 1

namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable [IsAlgClosed k] (law : AbelianLaws d)

include law in
theorem power_stabilizer (n : ℕ) (z : pt ⟶ G.X) :
    Nonempty ((Scheme.Modules.pullback (G.moves.move z)).obj (G.Q.rep (n • R.bundle)) ≅
      G.Q.rep (n • R.bundle)) ↔ z^n = 1 := by
  rw [← G.Q.pull_iff G.Q,G.bundle]
  change G.Q.pullClass G.Q (rightTranslate z).left _ = _ ↔ _
  rw [translation_iff G.p G.prod G.P G.Q G.S G.sep G.t law G.principal]
  constructor
  · intro h
    apply Fan.IsLimit.hom_ext G.prod
    intro i
    change (z^n) ≫ G.p i = (1 : pt ⟶ G.X) ≫ G.p i
    rw [pow_comp,one_comp,h]
  · intro h i
    rw [← pow_comp,h,one_comp]

include law in
theorem bundle_perfect (perfect : pointPerfection k) (n : ℕ) (unit : (n : k) ≠ 0)
    (t : G.BundleGroup (n • R.bundle)) (h : ∀ u, Commute t u) :
    (G.bundleTranslations (n • R.bundle)).ext.q t = 1 :=
  perfect G.X _ (G.Q.line _) G.moves (fun _ => rfl) n unit (G.power_stabilizer law n) t h

end ProductModel
end
end ACSP.Arithmetic.Dihedral
