import ACSP.TwistedDepth
import ACSP.LatticeTest

/-! # Restriction of a twisted depth-zero component to the split norm-one group -/
namespace ACSP.Sp.Line
open Matrix ClassSet
noncomputable section
variable {P K A : Type} [Field P] [Field K] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] {j : SL P →* A} {B : GL (Fin 2) P →* A}

def principalGL (O : Subring P) (t : ℕ) : Set (GL (Fin 2) P) :=
  {g | ∃ M ∈ integralRing O, g.val = 1 + (t:P) • M}

theorem split_depth (O : Subring P) (t : ℕ)
    (eq : ∀ h, B (SpecialLinearGroup.toGL h) = j h) :
    twistedDepth B GeneralLinearGroup.det (principalGL O t) K ≤ depthZero O t j K := by
  apply twistedDepth_le
  intro f lc fix L
  refine Submodule.subset_span ⟨lc.comp_continuous (continuous_id.mul continuous_const),L,?_⟩
  intro h hh z
  have prod : GeneralLinearGroup.det (SpecialLinearGroup.toGL h) = 1 := by
    apply Units.ext
    exact SpecialLinearGroup.det_coe h
  have det : GeneralLinearGroup.det (L⁻¹ * SpecialLinearGroup.toGL h * L) = 1 := by
    rw [map_mul,map_mul,prod,mul_one,map_inv,inv_mul_cancel]
  have e := fix (L⁻¹ * SpecialLinearGroup.toGL h * L) hh det (z * B L)
  rw [map_mul,map_mul,map_inv,eq,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at e
  exact e

end
end ACSP.Sp.Line
