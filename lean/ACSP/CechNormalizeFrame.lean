import ACSP.PointImageNormalize
import ACSP.PointImageAffine
import ACSP.LineAffineFrame
import ACSP.RationalFrameValue
import ACSP.CechIdealInversion

/-! # Normalizing evaluation at the origin by a local frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    {M L : X.Modules} {z : Spec (CommRingCat.of k) ⟶ X}
    {N : (Spec (CommRingCat.of k)).Modules}
set_option maxHeartbeats 1200000

namespace BasisAtZero
variable (B : BasisAtZero p M D)
    [AlgebraicGeometry.IsIntegral X] (free : LocalFrameMap.locallyFreeOne M)
    (atPt : B.point ≫ (D.affine o).fromSpec = z)
    (g : M ⟶ (pushforward z).obj N) [Epi g]
    (triv : k ≃ₗ[k] Sections p ((pushforward z).obj N) ⊤)

omit [AlgebraicGeometry.IsIntegral X] in
theorem unit_value : fiber B B.τ = 1 := by
  have h := fiber_scale B 1
  rw [scale,map_one,one_smul,map_one] at h
  exact h

include free atPt triv in
theorem detects (x : term p M D {o}) (e : onSections p g (region D {o}) x = 0) :
    fiber B x = 0 := by
  by_contra nz
  have gen := (B.nonzero_iff (B.frame free) x).mp nz
  unfold basePoint at gen
  rw [atPt] at gen
  exact PointImage.nonzero g triv gen e

include free atPt in
theorem normalize :
    ∃ c : kˣ, ∀ x : term p M D {o},
      onSections p (scalarMap p M c.val ≫ g) (region D {o}) x =
        restrict p _ (show (region D {o}) ≤ ⊤ from le_top) (triv (fiber B x)) := by
  obtain ⟨a,ha⟩ := PointImage.span triv (U := (region D {o})) (onSections p g (region D {o}) B.τ)
  have nz : a ≠ 0 := by
    intro h
    rw [h,zero_smul] at ha
    exact one_ne_zero (B.unit_value.symm.trans (B.detects free atPt g triv _ ha))
  refine ⟨(Units.mk0 a nz)⁻¹,fun x => ?_⟩
  obtain ⟨b,hb⟩ := PointImage.span triv (U := (region D {o})) (onSections p g (region D {o}) x)
  have e := B.detects free atPt g triv (x - (b / a) • B.τ) (by
    rw [map_sub,_root_.map_smul,ha,hb,smul_smul,div_mul_cancel₀ b nz,sub_self])
  rw [map_sub,_root_.map_smul,B.unit_value,smul_eq_mul,mul_one,sub_eq_zero] at e
  change onSections p g (region D {o}) (a⁻¹ • x) = _
  rw [_root_.map_smul,hb,smul_smul,mul_comm,← div_eq_mul_inv,← e,
    ← _root_.map_smul,← _root_.map_smul,smul_eq_mul,mul_one]

end BasisAtZero
end
end ACSP.Inversion.ProjectivePair.Cech

