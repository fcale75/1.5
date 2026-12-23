import ACSP.SnapperCubePath
import ACSP.SnapperTorsion

/-! # Euler characteristics of pullbacks along a pencil of morphisms -/
namespace ACSP.Polarization.Snapper
noncomputable section
variable {B : Type} [AddCommGroup B]
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair.Cech
open LocalFrameMap PicardSystem
variable {k A : Type} [Field k] [AddCommGroup A] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y] [IsCommMonObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    (P : PicardSystem Y.left A) (Q : PicardSystem X.left B) (S : PicardProducts Y)
attribute [local instance] PicardProducts.c PicardProducts.a

include S in
theorem pull_family (projective : HasAmple X) (a : A) (f g : X ⟶ Y) :
    ∃ p : Polynomial ℝ, ∀ n : ℕ,
      p.eval (n:ℝ) = (Euler.chi Q (P.pullClass Q (f^n*g).left a) : ℝ) := by
  have cube : CubeLaw (fun u : X ⟶ Y => P.pullClass Q u.left a) :=
    ⟨P.at_one Q a,P.cube_law Q S.double S.triple
      (S.universal.faces P S.double S.triple) a⟩
  exact cube_path cube f g (Euler.chi Q) (all_directions Q projective)

end
end ACSP.Polarization.Snapper
