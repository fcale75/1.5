import ACSP.PicardTripleDifference

/-! # Restricting a product polarization to one coordinate

An endomorphism retaining the i-th coordinate annihilates all other
summands in the Picard group because all other projections are constant. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B D : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] {X Y Z : Over (Spec (CommRingCat.of k))} [GrpObj X]
set_option maxHeartbeats 1800000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (R : PicardSystem Z.left D)

variable {J : Type} [Fintype J] [DecidableEq J] (π : J → (Y ⟶ X))

theorem projection_pull (a : A) (L : B) (product : L = ∑ i, P.pullClass Q (π i).left a)
    (i : J) (e : Y ⟶ Y) (coordinates : ∀ j, e ≫ π j = if j = i then π j else 1) :
    Q.pullClass Q e.left L = P.pullClass Q (π i).left a := by
  rw [product,map_sum]
  have comp (j : J) :
      Q.pullClass Q e.left (P.pullClass Q (π j).left a) = P.pullClass Q (e ≫ π j).left a :=
    (P.pull_comp Q Q _ _ a).symm
  rw [Finset.sum_eq_single i,comp,coordinates,ite_eq_left rfl]
  · intro j _ ne
    rw [comp,coordinates,ite_eq_right ne,P.at_one]
  · simp

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
open Matrix

theorem coordinate_polar (a : A) (L : B) (product : L = ∑ i, P.pullClass Q (π i).left a)
    (polar : B →+ R) (unit : polar L = 1) (incl : Matrix I I ℤ →+* R)
    (i : J) (b : I) (e : Y ⟶ Y) (coordinates : ∀ j, e ≫ π j = if j = i then π j else 1)
    (natural : ∀ M, polar (Q.pullClass Q e.left M) =
        incl (Matrix.single b b 1) * polar M * incl (Matrix.single b b 1)) :
    polar (P.pullClass Q (π i).left a) = incl (Matrix.single b b 1) := by
  rw [← P.projection_pull Q π a L product i e coordinates,natural,unit,_root_.mul_one,
    ← map_mul,Matrix.single_mul_single_same,_root_.one_mul]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
