import AmpleIncreasing
import ACSP.LineClosedDetection
import ACSP.SnapperAvoidance

/-! # The square of an effective class is generated

At a prescribed point choose opposite translates of a nonzero section
which are both nonvanishing. Their product belongs to twice the class.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW



local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k

include S in
theorem effective_generated (a : A) (s : Γ(P.rep a,⊤)) (nz : s ≠ 0) :
    generated P (2 • a) := by
  have := PrimeProduct.commutes X 2
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z,cl,m⟩ : ∃ z : X.left, IsClosed ({z} : Set X.left) ∧ GeneratesNear (P.rep a) z s := by
    by_contra! h
    exact nz (closed_detection (P.line a) s (fun x _ hx => h x hx))
  let b : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cl) (pointOfClosedPoint_comp X.hom z cl)
  obtain ⟨V,hv,hz,fr⟩ := m
  have inc : (V : Set X.left) ⊆ locus (P.rep a) s := fun _ hx => ⟨V,hv,hx,fr⟩
  have mem : (1 : pt ⟶ X).left o ∈ (rightTranslate b).left ⁻¹ᵁ V := by
    change ((1 : pt ⟶ X) ≫ rightTranslate b).left o ∈ V
    rw [translate_point,_root_.one_mul,show b.left o = z from pointOfClosedPoint_apply X.hom z cl _]
    exact hz
  intro x
  obtain ⟨t,h⟩ := both_translates (fun _ : Unit => (rightTranslate b⁻¹).left x) _ mem
  have step (u : pt ⟶ X)
      (e : (rightTranslate b⁻¹).left x ∈ (rightTranslate u).left ⁻¹ᵁ (rightTranslate b).left ⁻¹ᵁ V) :
      (rightTranslate u).left x ∈ locus (P.rep a) s := by
    apply inc
    change (rightTranslate b⁻¹ ≫ rightTranslate u ≫ rightTranslate b).left x ∈ V at e
    rw [← translate_mul,← translate_mul,show b⁻¹ * (u * b) = u by
      rw [_root_.mul_comm u b,inv_mul_cancel_left]] at e
    exact e
  have eq := P.translates_add S.double S.triple (S.universal.faces P S.double S.triple) a t t⁻¹
  rw [mul_inv_cancel,translate_one,show (𝟙 X : X ⟶ X).left = 𝟙 X.left from rfl,P.pull_id,
    sub_self] at eq
  have e : 2 • a = P.pullClass P (rightTranslate t).left a +
      P.pullClass P (rightTranslate t⁻¹).left a := by
    rw [two_smul]
    apply sub_eq_zero.mp
    rw [show a + a - (P.pullClass P (rightTranslate t).left a +
      P.pullClass P (rightTranslate t⁻¹).left a) =
      -((P.pullClass P (rightTranslate t).left a - a) +
      (P.pullClass P (rightTranslate t⁻¹).left a - a)) by abel,← eq,neg_zero]
  have cut : cuts P a (locus (P.rep a) s) := ⟨s,rfl⟩
  obtain ⟨w,hw⟩ := (cut.pull P (rightTranslate t).left).add (cut.pull P (rightTranslate t⁻¹).left)
  rw [e]
  refine ⟨w,?_⟩
  change x ∈ locus _ w
  rw [hw]
  exact ⟨step t (h ()).1,step _ (h ()).2⟩

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.effective_generated
