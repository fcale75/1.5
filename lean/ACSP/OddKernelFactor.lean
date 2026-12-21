import ACSP.OddKernelPoints
import ACSP.OddTensorChart

/-! # The first factor and its line bundle from the kernel of the given projection -/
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

def kernelFactor (split : i ≫ p = 𝟙 Y) (free : locallyFreeOne L)
    (reg : RegularAlong X.hom (fun x : e.range => origin (u (.ofAdd x.val)).left) D₁.functions)
    (sec : D₁.Y →ₗ[k] Sections (K₀).hom ((Scheme.Modules.pullback (inclusion p).left).obj L) ⊤)
    (eval : ∀ x (y : D₁.Y), GeneratesNear ((Scheme.Modules.pullback (inclusion p).left).obj L) (origin (liftPoint p u e kill x).left) (sec y) ↔ y.val x ≠ 0)
    (tensor : TensorPairing ((Scheme.Modules.pullback (first p i split).left).obj ((Scheme.Modules.pullback (inclusion p).left).obj L))
      ((Scheme.Modules.pullback p.left).obj N) L) :
    FirstFactor u e.range.subtype p L N D₁ where
  Z := K₀
  fst := first p i split
  inc := inclusion p
  retract := inclusion_first p i split
  pt x := origin (liftPoint p u e kill x).left
  points x := congrArg (fun b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X => origin b.left)
    (liftPoint_inc p u e kill x)
  regular := by
    have eq (x : e.range) : (first p i split).left (origin (u (.ofAdd x.val)).left) =
        origin (liftPoint p u e kill x).left := by
      rw [← liftPoint_inc p u e kill x]
      have h : (liftPoint p u e kill x ≫ inclusion p) ≫ first p i split =
          liftPoint p u e kill x := by rw [Category.assoc,inclusion_first,Category.comp_id]
      exact congrArg (fun b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K₀ => origin b.left) h
    have r := reg.comp (Over.w (first p i split))
    simp only [eq] at r
    exact r
  M := ((Scheme.Modules.pullback (inclusion p).left).obj L)
  line := by
    apply line_of_free
    intro x
    obtain ⟨V,hx,t,ht⟩ := free ((inclusion p).left x)
    exact ⟨(inclusion p).left ⁻¹ᵁ V,hx,_,inverseImage_frame (inclusion p).left ht⟩
  sections := sec
  value := eval
  tensor := tensor

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
