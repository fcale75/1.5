import ACSP.DihedralSurfaceDimension

/-! # From surjectivity of restriction and injectivity of multiplication to both isomorphisms -/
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

abbrev surfaceRat :=
  Over.w (CurveSquare.origin G.V.E)

abbrev ordinaryRestriction :=
  induced (Over.w G.V.surface) (alongSection (G.surfaceIso S))

structure SurfaceData where
  basis : k ≃ₗ[k] functionsSpace G.V.E
  sec : functions (G.V.E ⨯ G.V.E).left ⟶ S.vanishing G.surfaceRat (G.yClass S)
  gen : spans S G.surfaceRat sec
  onto : Function.Surjective (G.ordinaryRestriction S)
  inj : Function.Injective (coefficient (G.V.E ⨯ G.V.E).hom sec)

theorem ordinary_bound (law : AbelianLaws d) (nz : Nontrivial (G.ordinary.space R.bundle)) :
    FiniteDimensional k (G.ordinary.space R.bundle) ∧
      Module.finrank k (G.ordinary.space R.bundle) = 1 := by
  have : Nontrivial (G.ordinary.space ((1:ℕ) • R.bundle)) := by rwa [one_smul]
  have h := G.model.dimension law 1 (by decide)
  rw [one_smul,one_pow] at h
  exact h

namespace SurfaceData
variable {G S} (T : G.SurfaceData S)

def evaluation :
    Evaluation k (space (G.V.E ⨯ G.V.E).hom (S.vanishing G.surfaceRat (G.yClass S)))
      (space (G.V.E ⨯ G.V.E).hom (S.rep (G.yClass S))) where
  «ι» := S.atBoundary G.surfaceRat _
  π := S.forgetPoint G.surfaceRat _
  exact := S.exact_forget _ _
  surj := S.forget_onto _ _
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have h := LinearMap.mem_ker.mpr hc
    rw [S.exact_value] at h
    obtain ⟨x,rfl⟩ := h
    exact eval_zero S G.surfaceRat T.sec T.gen x

def fromAxes :=
  (coefficient (G.V.E ⨯ G.V.E).hom T.sec).comp
    ((twoPulls G.V.E).comp (T.basis.prodCongr T.basis).toLinearMap)

theorem comparisons (law : AbelianLaws d) :
    Function.Bijective (G.ordinaryRestriction S) ∧ Function.Bijective T.fromAxes :=
  surface_dimension T.evaluation T.fromAxes
    (T.inj.comp (twoPulls_injective.comp (T.basis.prodCongr T.basis).injective))
    _ T.onto (G.ordinary_bound law)

end SurfaceData
end RowData
end
end ACSP.Arithmetic.Dihedral
