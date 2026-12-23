import ACSP.DihedralSurfaceBasis

/-! # The two matrices in a common basis of the pointed cohomology of the product -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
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
variable {W : Type} [AddCommGroup W] [Module Dᵐᵒᵖ W] {H : Form Dᵐᵒᵖ W}
    {P : H.UnitPair} (F : P.Frame m) [CharZero D] [CharZero Dᵐᵒᵖ]

theorem reflection_action :
    ∃ c : k, ∀ w, T.coords law (G.pointed.pull
      (F.integralRep incl (F.reflection incl)⁻¹) (R.invariant F _) w) =
      c • ((T.coords law w).1,-(T.coords law w).2) := by
  have := CurveSquare.proper G.V.E
  have := CurveSquare.integral G.V.E
  let f := F.integralRep incl (F.reflection incl)⁻¹
  exact plane_reflection (E := G.V.E) (x := OddCohomology.identityPoint G.V.X)
    (y := (CurveSquare.origin G.V.E).left) (d := G.V.surface.left)
    (a := R.bundle) (b := G.yClass S) (f := G.system.act f) (g := CurveSquare.reflect G.V.E)
    G.Q S OddCohomology.identity_rat G.surfaceRat
    (congrArg Over.Hom.left G.V.surface_origin) (G.surfaceIso S) T.sec
    (Over.w G.V.surface) T.gen (T.comparisons law).1 (T.multiply_bijective law)
    T.basis (T.projections_onto law)
    (G.system.fixed f) (congrArg Over.Hom.left (CurveSquare.reflect_zero G.V.E))
    ((G.system.classes f R.bundle).trans (R.invariant F (F.reflection incl)⁻¹))
    (congrArg Over.Hom.left (G.V.surface_reflect F incl))
    (G.system.over f) (prod.lift_fst _ _) (prod.lift_snd _ _)

theorem shear_action :
    ∃ c : k, ∀ w, T.coords law (G.pointed.pull
      (F.integralRep incl (F.shear incl)⁻¹) (R.invariant F _) w) =
      c • ((T.coords law w).1,(T.coords law w).2 + 2*(T.coords law w).1) := by
  have := CurveSquare.proper G.V.E
  have := CurveSquare.integral G.V.E
  let f := F.integralRep incl (F.shear incl)⁻¹
  exact plane_shear (E := G.V.E) (x := OddCohomology.identityPoint G.V.X)
    (y := (CurveSquare.origin G.V.E).left) (d := G.V.surface.left)
    (a := R.bundle) (b := G.yClass S) (f := G.system.act f) (g := CurveSquare.inverseShear G.V.E)
    G.Q S OddCohomology.identity_rat G.surfaceRat
    (congrArg Over.Hom.left G.V.surface_origin) (G.surfaceIso S) T.sec
    (Over.w G.V.surface) T.gen (T.comparisons law).1 (T.multiply_bijective law)
    T.basis (T.projections_onto law)
    (G.system.fixed f) (congrArg Over.Hom.left (CurveSquare.inverse_zero G.V.E))
    ((G.system.classes f R.bundle).trans (R.invariant F (F.shear incl)⁻¹))
    (congrArg Over.Hom.left (G.V.surface_inverse_shear F incl))
    (G.system.over f) (prod.lift_fst _ _) (prod.lift_snd _ _)

end SurfaceData
end RowData
end
end ACSP.Arithmetic.Dihedral
