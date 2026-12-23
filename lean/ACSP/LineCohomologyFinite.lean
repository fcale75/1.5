import ACSP.CoverComplexFiniteness
import ACSP.ChartFiniteComplex
import ACSP.LineAffineVanishing
import ACSP.CoherentQuotientIndex

/-! # Finite cohomology for invertible sheaves in characteristic two

The hypotheses are properness, integrality and a line bundle whose
positive powers supply an affine cover by nonvanishing loci.
The proof does not use Riemann–Roch or the abelian variety index theorem. -/
namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]

theorem of_ample {H L : X.Modules} (amp : ample H) (l : locallyFreeOne L) (n : ℕ) :
    FiniteDimensional k (sheafGroup p L n) := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from p]
    infer_instance
  obtain ⟨B,bg,Q,a,_,h⟩ := amp
  obtain ⟨ι,ft,⟨o⟩,_,_,⟨D⟩⟩ := line_cover ((ample_iff Q a).mpr h) l
  let := (fieldMap p).hom.toAlgebra
  have hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c := fun _ => rfl
  exact CoverComplex.sheaf_finite p D.U D.cover D.affine n l.acyclic
    (D.finite_complex o hk l n)

theorem line_finite (Z : Over (Spec (CommRingCat.of k))) [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] {H : Z.left.Modules} (amp : ample H) : lineFinite Z :=
  fun _ l n => of_ample Z.hom amp l n

end
end ACSP.Polarization.Finiteness
