import ACSP.CurveNegationFrame
import ACSP.LineFrameFaithful
import ACSP.PointGermFunctions

/-! # Inversion preserves the line bundle of the origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve
namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginChart p c L)


variable (D : PointFrames p c L)
    (neg : X ⟶ X) (inv : ∀ z, c z ≫ neg = c (-z))

include H D inv in
theorem symmetric [AlgebraicGeometry.IsIntegral X] [JacobsonSpace X]
    (shift : Points k → (X ⟶ X)) (move : ∀ a z, c z ≫ shift a = c (z+a)) :
    Nonempty ((Scheme.Modules.pullback neg).obj L ≅ L) := by
  have g := PointGerm.germs D.rat D.cover shift move neg inv
  apply ((H.bases D).same_pull_iff (H.bases D) g neg Neg.neg inv).mp
  apply (H.bases D).same_of_local g _ 1
  intro z
  by_cases h : z = 0
  · subst z
    let U := H.B ⊓ neg ⁻¹ᵁ H.B
    let i : U ≤ H.B := inf_le_left
    have mem : origin (c 0) ∈ neg ⁻¹ᵁ H.B := by
      have h0 : origin (c (-0)) ∈ H.B := by rw [neg_zero]; exact H.near
      rw [← inv 0] at h0
      exact h0
    refine ⟨U,⟨H.near,mem⟩,LocalFrameMap.res L i
      (X.presheaf.map (homOfLE H.inside).op (1+H.w) • H.e),fun y hy => ?_⟩
    have hn : origin (c (-y)) ∈ H.B := by rw [← inv y]; exact hy.2
    rw [PointFrames.ev_restrict,H.neg_frame D y (i hy) hn,LocalFunctions.pullFrame,neg_zero]
    exact H.infinity_coordinate D (-y) hn
  · refine ⟨H.A,(H.on_affine z).mpr h,H.a,fun y hy => ?_⟩
    have hn := (H.on_affine (-y)).mpr (neg_ne_zero.mpr ((H.on_affine y).mp hy))
    have eq := H.affine_coordinate D (-z) (-y) (neg_ne_zero.mpr h) hn
    rw [H.affine_one] at eq ⊢
    exact eq

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
