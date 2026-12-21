import ACSP.OddGeometricFactor
import ACSP.PointGermFunctions

/-! # Translation and negation on the geometric points of the kernel -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "K₀" => equalizer p (1 : X ⟶ Y)


variable {G : Type} [AddCommGroup G] (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))


open ACSP.Arithmetic.HamiltonSplit LocalFrameMap
variable {L : X.left.Modules} {N : Y.left.Modules} {D₁ : LocalFunctions.FirstBundle k e.range}




include split in
theorem lift_first (a : e.range) :
    u (.ofAdd a.val) ≫ first p i split = liftPoint p u e kill a := by
  rw [← liftPoint_inc p u e kill a,Category.assoc,inclusion_first,Category.comp_id]

def shift (split : i ≫ p = 𝟙 Y) (a : e.range) : K₀ ⟶ K₀ :=
  inclusion p ≫ rightTranslate (u (.ofAdd a.val)) ≫ first p i split

theorem lift_shift (a y : e.range) :
    (liftPoint p u e kill y).left ≫ (shift p i u e split a).left =
      (liftPoint p u e kill (y+a)).left := by
  change (liftPoint p u e kill y ≫ shift p i u e split a).left = _
  rw [shift,← Category.assoc,liftPoint_inc,← Category.assoc,translate_point,← map_mul]
  exact congrArg (fun m : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K₀ => m.left)
    (lift_first p i split u e kill (y+a))

def negation (split : i ≫ p = 𝟙 Y) : K₀ ⟶ K₀ :=
  inclusion p ≫ (𝟙 X)⁻¹ ≫ first p i split

theorem lift_neg (y : e.range) :
    (liftPoint p u e kill y).left ≫ (negation p i split).left =
      (liftPoint p u e kill (-y)).left := by
  change (liftPoint p u e kill y ≫ negation p i split).left = _
  rw [negation,← Category.assoc,liftPoint_inc,← Category.assoc,GrpObj.comp_inv,
    Category.comp_id,← map_inv]
  exact congrArg (fun m : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K₀ => m.left)
    (lift_first p i split u e kill (-y))

include split in
theorem kernel_irreducible [PreirreducibleSpace X.left] : PreirreducibleSpace (K₀).left := by
  apply Function.Surjective.preirreducibleSpace (first p i split).left.continuous
  intro z
  exact ⟨(inclusion p).left z,congrArg (fun m : K₀ ⟶ K₀ => m.left z)
    (inclusion_first p i split)⟩

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
