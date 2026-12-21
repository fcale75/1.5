import ACSP.GenericFibreCoordinates

/-! # The generic fibre in a faithful matrix representation

Use the entries of the matrix and its inverse. An identification on
rational points has to agree with these coordinates. The equality of
the two rings of functions is then a theorem. -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv MvPolynomial
noncomputable section
variable {R I : Type} [CommRing R] [HopfAlgebra ℤ R]
set_option maxHeartbeats 1400000

open IntegralRows Hermitian
variable {G W : Type} [Group G] [AddCommGroup W] (ρ : G → W ≃+ W)

def matrixModel (R : Type) [CommRing R] [HopfAlgebra ℤ R] (ρ : G → W ≃+ W) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (b : W ≃+ (T → ℚ))
    (e : Points R ℚ ≃* G) (C : ClosedCoordinates R (Positions T)),
    ∀ x, C.coords ℚ x = actionEntries ρ b (e x)

variable {ρ}

theorem matrixModel.identifies (h : matrixModel R ρ) : identifies R ρ := by
  obtain ⟨T,finite,dec,b,e,C,eq⟩ := h
  refine ⟨T,finite,dec,b,e,?_⟩
  have hC : C.coords ℚ = actionEntries ρ b ∘ e := funext eq
  rw [C.regular_eq,hC]

variable [Algebra.FiniteType ℤ R] {D : Type} [DivisionRing D] [StarRing D] [Module D W]
    {H : Form D W}

theorem matrixModel.isometry_kernel (h : matrixModel R (definingAction H)) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (b : W ≃+ (T → ℚ)),
      Nonempty (congruenceKernel R ≃ₜ* (projection (latticeRepresentation H b)).ker) := by
  obtain ⟨T,finite,dec,b,e,eq⟩ := h.identifies
  exact ⟨T,finite,dec,b,kernel_equiv R (basisModel H b) e eq⟩

theorem matrixModel.infinite (h : matrixModel R (definingAction H))
    (inf : ActionInfinite (definingAction H)) :
    Infinite (Kernel.Ab (congruenceKernel R)) ∧ Infinite (congruenceKernel R) :=
  isometry_infinite R H h.identifies inf

end
end ACSP.Arithmetic.Principal.AffineGroup
