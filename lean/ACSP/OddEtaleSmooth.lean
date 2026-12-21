import ACSP.OddEtaleCharts
import ACSP.RealizedQuotient

/-! # Odd multiplication on a smooth commutative group scheme in characteristic two -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    {n : ℕ} (odd : Odd n)
set_option maxHeartbeats 2800000

set_option backward.isDefEq.respectTransparency false in
theorem odd_etale : ProjectivePair.Cech.LocalFrameMap.oddEtale G := by
  intro m hm
  let f := ((𝟙 G)^m).left
  let C := G.left.affineCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) (f := f) C).mpr
  intro i
  let D := ((C.pullback₁ f).X i).affineCover
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) D).mpr
  intro j
  apply chart_etale G hm (C.f i) (D.f j ≫ (C.pullback₁ f).f i)
  rw [Category.assoc,Category.assoc,Scheme.Cover.pullbackHom_map]

end
end ACSP.Inversion.SquareZero
