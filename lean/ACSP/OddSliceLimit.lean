import ACSP.OddSliceStep

/-! # Restricting to the complementary factor in the direct limit -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 800000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]


open scoped Classical

def atOrigin : Limit D L van →ₗ[k] Limit E N S.levels :=
  Module.DirectLimit.lift k OddIndex (H D L) (step D L van)
    (fun j => (inc E N S.levels j).comp (S.restrict D E j 0)) (by
      intro j l h z
      rw [LinearMap.comp_apply,LinearMap.comp_apply,S.restrict_step,smul_zero,inc_step])

theorem atOrigin_inc (j : OddIndex) (x : H D L j) :
    S.atOrigin D E van (inc D L van j x) = inc E N S.levels j (S.restrict D E j 0 x) := by
  unfold atOrigin inc
  erw [Module.DirectLimit.lift_of]
  rfl

theorem atOrigin_initial (x : firstCohomology X.hom D L) :
    S.atOrigin D E van (inc D L van 1 (fromBase D L van 1 x)) =
      inc E N S.levels 1 (fromBase E N S.levels 1 (S.base D E 0 x)) := by
  rw [S.atOrigin_inc,S.restrict_base,smul_zero]

end SliceBundle

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
