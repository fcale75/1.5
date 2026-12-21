import ACSP.OddSliceBundle
import ACSP.OddEvaluationSheaf

/-! # The translation identity holds on the entire cohomology group -/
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

variable [AlgebraicGeometry.IsIntegral Y.left] [IsProper Y.hom]

theorem restrict_translate (j : OddIndex) (a : P)
    (g : (motions u j).Pair (bundle L j)) (hg : g.x.toAdd.val = inc₁ a) (x : P) :
    letI := g.iso
    ∃ c : kˣ, ∀ b, S.restrict D E j x (thetaOnFirst X.hom D (van j) g.lift g.over b) =
      c.val • S.restrict D E j (x+a) b := by
  have := g.iso
  have := g.invertible
  have e : (sliceAt u inc₁ i x).left ≫ g.t = (sliceAt u inc₁ i (x+a)).left := by
    rw [g.eq]
    change (sliceAt u inc₁ i x ≫ rightTranslate (u (.ofAdd g.x.toAdd.val))).left = _
    rw [hg,slice_move]
  exact translated_pullback_first D E (van j) (S.levels j) identity_rat
    (free_bundle N S.line j) g.lift g.over (Over.w _) (Over.w _) e (S.atLevel x j)
    (S.atLevel (x+a) j)

end SliceBundle

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
