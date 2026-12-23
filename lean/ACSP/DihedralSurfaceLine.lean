import ACSP.DihedralSurfaceEndomorphisms
import ACSP.DihedralRowModel

/-! # The bundle on the square is the pullback of the origin class along the second projection -/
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

def yClass : L :=
  G.P.pullClass S (prod.snd : G.V.E ⨯ G.V.E ⟶ G.V.E).left G.a

theorem surface_class : G.Q.pullClass S G.V.surface.left R.bundle = G.yClass S := by
  have b : R.bundle = geometricLine G.V.p G.P G.Q G.a G.t := G.model.bundle
  have e (f : G.V.X ⟶ G.V.E) (a : G.A) :
      G.Q.pullClass S G.V.surface.left (G.P.pullClass G.Q f.left a) =
        G.P.pullClass S (G.V.surface ≫ f).left a :=
    (G.P.pull_comp G.Q S f.left G.V.surface.left a).symm
  rw [b]
  simp only [geometricLine,crossClass,map_add,map_sub,map_sum,e,comp_mul,G.V.surface_proj]
  simp [G.P.at_one,yClass]

def surfaceIso :
    (Scheme.Modules.pullback G.V.surface.left).obj (G.Q.rep R.bundle) ≅
      S.rep (G.yClass S) :=
  ((G.Q.pull_iff S _ _ _).mp (G.surface_class S)).some

end RowData
end
end ACSP.Arithmetic.Dihedral
