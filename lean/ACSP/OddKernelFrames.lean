import ACSP.LineSchemeRetract

/-! # Local frames on the kernel of the split projection -/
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


variable [IsProper X.hom] [IsAlgClosed k]

include split in
omit [IsAlgClosed k] in
theorem kernel_proper : IsProper (K₀).hom :=
  proper_retract (inclusion p) (first p i split) (inclusion_first p i split)

include split in
omit [IsProper X.hom] [IsAlgClosed k] in
theorem kernel_reduced [AlgebraicGeometry.IsReduced X.left] : AlgebraicGeometry.IsReduced (K₀).left :=
  reduced_retract (inclusion p).left (first p i split).left
    (congrArg (fun a : K₀ ⟶ K₀ => a.left) (inclusion_first p i split))

include split proj in
theorem closed_cover (z : (K₀).left) (cl : IsClosed ({z} : Set (K₀).left)) :
    ∃ x : e.range, origin (liftPoint p u e kill x).left = z := by
  have := kernel_proper p i split
  let a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K₀ :=
    Over.homMk (pointOfClosedPoint (K₀).hom z cl) (pointOfClosedPoint_comp (K₀).hom z cl)
  obtain ⟨x,hx⟩ := (points_bijective p i u e kill proj).2 a
  refine ⟨x,?_⟩
  rw [hx]
  exact pointOfClosedPoint_apply (K₀).hom z cl _

def kernelFrames (split : i ≫ p = 𝟙 Y)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (free : locallyFreeOne L) : PointFrames (K₀).hom (fun x : e.range => (liftPoint p u e kill x).left) ((Scheme.Modules.pullback (inclusion p).left).obj L) := by
  have line : locallyFreeOne ((Scheme.Modules.pullback (inclusion p).left).obj L) := by
    intro x
    obtain ⟨V,hx,t,ht⟩ := free ((inclusion p).left x)
    exact ⟨(inclusion p).left ⁻¹ᵁ V,hx,_,inverseImage_frame (inclusion p).left ht⟩
  have line' := line
  choose W mem t ht using line'
  exact ⟨fun x => Over.w (liftPoint p u e kill x),
    fun x => ⟨_,mem _,t _,ht _⟩,closed_cover p i split u e kill proj,line⟩

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
