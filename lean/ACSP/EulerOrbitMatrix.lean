import ACSP.EulerSeparateOrbit
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap ACSP.TwoLines.FiniteKernel
open FiniteDegree
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

omit [IsAlgClosed k] in
theorem det_by_value {R G : Type} [CommRing R] [Fintype G] [DecidableEq G]
    (v : R →+* k) (A : Matrix G G R)
    (diag : ∀ i j, v (A i j) = 0 ↔ i ≠ j) : A.det ≠ 0 := by
  have eq : v.mapMatrix A = Matrix.diagonal (fun i => v (A i i)) := by
    ext i j
    change v (A i j) = _
    by_cases e : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ e,(diag i j).mpr e]
  intro z
  have h := v.map_det A
  rw [eq,Matrix.det_diagonal,z,map_zero] at h
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => fun e => (diag i i).mp e rfl) h.symm

variable [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [IsFinite f.left] [Etale f.left]

theorem orbit_matrix [Fintype (deckSubgroup f)] [DecidableEq (deckSubgroup f)]
    {U : Y.left.Opens} (aff : IsAffineOpen U)
    (h : origin (1 : pt ⟶ X).left ∈ f.left ⁻¹ᵁ U) :
    ∃ b : deckSubgroup f → Γ(X.left,f.left ⁻¹ᵁ U),
      (Matrix.of fun g i : deckSubgroup f =>
        deckRing ((coverTranslations f (Rigidity.fibres f)).over g) U (b i)).det ≠ 0 := by
  choose b hb using separate_orbit f aff h
  exact ⟨b,det_by_value (RationalValue.value (1 : pt ⟶ X).left h) _ (fun g i => hb i g)⟩

end
end ACSP.Polarization.Euler
