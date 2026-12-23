import ACSP.WeierstrassGroupScheme
import ACSP.EllipticOriginPolarization

/-! # Specializing the general geometric theorems to y² + y = x³ -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

theorem geometric_cubic_of_weierstrass (D : AbelianInvariants k)
    (model : weierstrassModel D) (rank : ellipticEndRank D)
    (origin : simpleOriginPolarizes D) (closed : principalClosed D)
    (laws : AbelianLaws D) (pic : PicardFunctor) (univ : poincareExistence k) :
    geometricCubic k := by
  obtain ⟨X,grp,pr,geom,u,j,op,dim,base,points⟩ := model (HamiltonCurve.E k)
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  refine ⟨X,grp,pr,geom,u,j,op,base,points,rank.on_curve u dim,?_⟩
  intro A _ R T O charts
  have pol := origin.from_charts O T dim charts
  exact ⟨closed.on_curve O T pol,geometric_index_of_abelian_laws O T laws pic univ dim pol charts⟩

end
end ACSP.Inversion.ProjectivePair.Cech
