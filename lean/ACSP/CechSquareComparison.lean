import ACSP.CechStableUniqueness
import ACSP.CechMatchFrame
import ACSP.CechProductBoundary

/-! # The initial square maps equivariantly into the evaluation sequence of sheaves -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    {M L : X.Modules} {z : Spec (CommRingCat.of k) ⟶ X}
    {N : (Spec (CommRingCat.of k)).Modules}
set_option maxHeartbeats 1200000


namespace PointSequence
variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    {η : M ⟶ (pushforward s).obj M} {over : s ≫ p = p} {inv : s ≫ s = 𝟙 X}
    (C : SquareChart η D over) (lin : Linearized η inv)
    [AlgebraicGeometry.IsIntegral X] (free : LocalFrameMap.locallyFreeOne M)
    (atPt : C.point ≫ (D.affine o).fromSpec = z)
    {g : L ⟶ (pushforward z).obj N} (A : PointSequence p D (PointImage.sequence g))

variable [CharP k 2] [IsAlgClosed k] [LocallyOfFiniteType p] [UniversallyClosed p]
    (van : indexOne p M D) (only : OnlyOrigin p s o)
    (freeL : LocalFrameMap.locallyFreeOne L)
    {b : L ⟶ (pushforward s).obj L} (r : A.Rigid A b)
    (ac : affineAcyclic (PointImage.sequence g).X₁)
local notation "V" => geometricCover C lin van only

include atPt free freeL in
theorem square_comparison (i : M ≅ L) (j : (pullback s).obj L ≅ L) (hj : b = alongSection j)
    (Q : (V).Square) :
    ∃ (a : M ≅ L) (H : Pull Q.seq A.extension (V).onIdeal
      (pullFirstOver over D D ac r.ideal)), H.classes = firstMap p D a.hom := by
  obtain ⟨c,hc⟩ := A.match_frame C lin free atPt i
  let a := PointImage.scalarIso p M c ≪≫ i
  have rat : z ≫ p = 𝟙 _ := by rw [← atPt]; exact C.rat
  have eq := A.match_intertwines (C.symmetry lin) a.hom r hc rat freeL j hj
    Q.localSection Q.unit (η := η) Q.fixed
  exact ⟨a,A.comparePull (C.symmetry lin) van only a.hom r eq over ac hc (fun _ => rfl) Q,rfl⟩

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

