import ACSP.LineFrameFaithful
import ACSP.OddKernelFunctions

/-! # Translation on the kernel is the restriction of translation on the full group -/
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


include kill in
theorem shift_inclusion (x : e.range) :
    shift p i u e split x ≫ inclusion p =
      inclusion p ≫ rightTranslate (u (.ofAdd x.val)) := by
  let v := inclusion p ≫ rightTranslate (u (.ofAdd x.val))
  have h : v ≫ p = 1 := by
    unfold v
    rw [Category.assoc,
      translate_over p (u (.ofAdd x.val)) (kill x),inclusion_p]
  rw [shift,Category.assoc,Category.assoc,first_inclusion,← Category.assoc (inclusion p)]
  change v ≫ ((𝟙 X) / (p ≫ i)) = v
  rw [GrpObj.comp_div,Category.comp_id,← Category.assoc,h,one_comp,div_one]

def restrictShift (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (x : e.range) (L : X.left.Modules) :
    (Scheme.Modules.pullback (inclusion p ≫ rightTranslate (u (.ofAdd x.val))).left).obj L ≅
      (Scheme.Modules.pullback (shift p i u e split x).left).obj
        ((Scheme.Modules.pullback (inclusion p).left).obj L) :=
  (compositePull L (congrArg (fun a : K₀ ⟶ X => a.left)
    (shift_inclusion p i split u e kill x))).symm

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
