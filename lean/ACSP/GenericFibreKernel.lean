import ACSP.GenericFibreMap
import ACSP.CompareReductions

/-! # The congruence kernel depends only on the generic fibre -/
namespace ACSP.Arithmetic.Principal
open WithConv
noncomputable section
set_option maxHeartbeats 1800000

namespace AffineCoordinates
variable {G H Γ T : Type} [Group G] [Group H] [Group Γ]
    {i : Γ →* G} {A : Reductions Γ}

def along (X : AffineCoordinates i A T) (e : H ≃* G) :
    AffineCoordinates (e.symm.toMonoidHom.comp i) A T where
  injective := e.symm.injective.comp X.injective
  coords := X.coords ∘ e
  values := X.values
  agree x := by
    change X.coords (e (e.symm (i x))) = _
    rw [MulEquiv.apply_symm_apply,X.agree]
  integral := by
    intro g h
    obtain ⟨x,hx⟩ := X.integral (e g) h
    exact ⟨x,show e.symm (i x) = g by rw [hx,MulEquiv.symm_apply_apply]⟩
  congruent := X.congruent

end AffineCoordinates

namespace AffineGroup.GenericIso
variable {R S : Type} [CommRing R] [HopfAlgebra ℤ R] [CommRing S] [HopfAlgebra ℤ S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : GenericIso R S)

include e in
theorem kernel : Nonempty (congruenceKernel R ≃ₜ* congruenceKernel S) := by
  classical
  obtain ⟨r,hr⟩ := generators R
  obtain ⟨s,hs⟩ := generators S
  let X := model R r hr
  let Y := (model S s hs).along (e.pts ℚ)
  have rev : expressedBy Y.coords X.coords := by
    obtain ⟨P,hP⟩ := e.symm.polynomial s hs r hr
    refine ⟨P,fun x a => ?_⟩
    have eq := hP (e.pts ℚ x) a
    change X.coords ((e.pts ℚ).symm (e.pts ℚ x)) a = _ at eq
    rw [MulEquiv.symm_apply_apply] at eq
    exact eq
  exact Reductions.compare_families _ _ (reductions R) (reductions S)
    X.injective Y.injective (X.refine Y (e.polynomial r hr s hs)) (Y.refine X rev)

end AffineGroup.GenericIso
end
end ACSP.Arithmetic.Principal
