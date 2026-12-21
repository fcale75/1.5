import ACSP.PicardBilinear

/-! # Inversion and the polarization of the diagonal restriction -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k A B C : Type} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (H : Poincare X) (P : PicardSystem X.left A) (S : PicardSystem (X ⨯ X).left B)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
set_option maxHeartbeats 1700000

variable (T : PicardSystem (X ⨯ X ⨯ X).left C)
    {P S} {b : B} (cube : faces S T)

def diagonalClass (P : PicardSystem X.left A) (S : PicardSystem (X ⨯ X).left B) (b : B) : A :=
  S.pairValue P b (𝟙 X) (𝟙 X)

include cube in
theorem normalized.inv_first (h : normalized P S b) (f g : X ⟶ X) :
    S.pairValue P b f⁻¹ g = -(S.pairValue P b f g) := by
  have e := h.add_first T P cube f⁻¹ f g
  rw [inv_mul_cancel,h.first] at e
  exact eq_neg_of_add_eq_zero_left e.symm

include cube in
theorem normalized.inv_second (h : normalized P S b) (f g : X ⟶ X) :
    S.pairValue P b f g⁻¹ = -(S.pairValue P b f g) := by
  have e := h.add_second T P cube f g⁻¹ g
  rw [inv_mul_cancel,h.second] at e
  exact eq_neg_of_add_eq_zero_left e.symm

include cube in
theorem normalized.symmetric (h : normalized P S b) :
    P.pullClass P (inverseMap X) (diagonalClass P S b) = diagonalClass P S b := by
  unfold inverseMap diagonalClass
  rw [pair_pull,Category.comp_id,h.inv_first T cube,h.inv_second T cube,neg_neg]

include cube in
theorem normalized.polarization (h : normalized P S b) (y : pt ⟶ X) :
    P.pullClass P (rightTranslate y).left (diagonalClass P S b) - diagonalClass P S b =
      S.pairValue P b (𝟙 X) (toBase X ≫ y) + S.pairValue P b (toBase X ≫ y) (𝟙 X) := by
  have z : S.pairValue P b (toBase X ≫ y) (toBase X ≫ y) = 0 := by
    rw [pairValue,← prod.comp_lift]
    exact S.constant P (prod.lift y y) b
  unfold diagonalClass
  rw [pair_pull,Category.comp_id,rightTranslate,h.add_first T P cube,
    h.add_second T P cube,h.add_second T P cube,z]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
