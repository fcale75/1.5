import ACSP.SnapperOppositeTranslates

/-! # A single multiple with a section nonzero at any prescribed finite set -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion Arithmetic.HamiltonSplit TateQuotient CurveMap Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a

def avoids (a : A) : Prop :=
  ∀ {I : Type} [Finite I] (x : I → X.left), ∃ W : X.left.Opens,
    cuts P a W ∧ ∀ i, x i ∈ W

theorem avoids_multiple [CharP k 2] (S : PicardProducts X) (a : A) (amp : ample (P.rep a)) :
    ∃ m : ℕ, 0 < m ∧ avoids P (m • a) := by
  have := PrimeProduct.commutes X 2
  obtain ⟨n,pos,U,mem,_,cut⟩ := (ample_iff P _).mp amp ((1 : pt ⟶ X).left o)
  refine ⟨n+n,by omega,?_⟩
  intro I _ x
  obtain ⟨t,h⟩ := both_translates x U mem
  refine ⟨_,?_,h⟩
  have eq := P.translates_add S.double S.triple (S.universal.faces P S.double S.triple)
    (n • a) t t⁻¹
  rw [mul_inv_cancel,translate_one,show (𝟙 X : X ⟶ X).left = 𝟙 X.left from rfl,P.pull_id] at eq
  have e : (n+n) • a = P.pullClass P (rightTranslate t).left (n • a) +
      P.pullClass P (rightTranslate t⁻¹).left (n • a) := by
    rw [add_nsmul]
    rw [sub_self] at eq
    apply sub_eq_zero.mp
    rw [show n • a + n • a - (P.pullClass P (rightTranslate t).left (n • a) +
      P.pullClass P (rightTranslate t⁻¹).left (n • a)) =
      -((P.pullClass P (rightTranslate t).left (n • a) - n • a) +
      (P.pullClass P (rightTranslate t⁻¹).left (n • a) - n • a)) by abel,← eq,neg_zero]
  rw [e]
  exact (cut.pull P (rightTranslate t).left).add (cut.pull P (rightTranslate t⁻¹).left)

end
end ACSP.Polarization.Snapper
