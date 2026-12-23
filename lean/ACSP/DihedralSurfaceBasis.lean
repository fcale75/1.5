import ACSP.DihedralSurfaceData

/-! # The two pullbacks span, by the ambient index bound -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {D O C : Type} [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} {R : EllipticRows B}
    {d : AbelianInvariants k} [IsAlgClosed k]
namespace RowData
variable (G : RowData R d) {L : Type} [AddCommGroup L]
    (S : PicardSystem (G.V.E ⨯ G.V.E).left L)
open FirstPull PointRestriction CurveSquare
namespace SurfaceData
variable {G S} (T : G.SurfaceData S) (law : AbelianLaws d)
include T law

theorem multiply_bijective :
    Function.Bijective (coefficient (G.V.E ⨯ G.V.E).hom T.sec) := by
  refine ⟨T.inj,fun y => ?_⟩
  obtain ⟨w,hw⟩ := (T.comparisons law).2.2 y
  exact ⟨twoPulls G.V.E ((T.basis.prodCongr T.basis) w),hw⟩

theorem projections_onto : Function.Surjective (twoPulls G.V.E) := by
  intro y
  obtain ⟨w,hw⟩ := (T.comparisons law).2.2 (coefficient (G.V.E ⨯ G.V.E).hom T.sec y)
  exact ⟨(T.basis.prodCongr T.basis) w,T.inj hw⟩

def coords : G.pointed.space R.bundle ≃ₗ[k] (k × k) :=
  planeCoords G.Q S OddCohomology.identity_rat G.surfaceRat
    (congrArg Over.Hom.left G.V.surface_origin) (G.surfaceIso S) T.sec
    (Over.w G.V.surface) T.gen (T.comparisons law).1 (T.multiply_bijective law)
    T.basis (T.projections_onto law)

end SurfaceData
end RowData
end
end ACSP.Arithmetic.Dihedral
