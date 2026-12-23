import ACSP.DihedralScalarMatrix

/-! # Injectivity on cohomology of the line bundle for scalar matrices -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (d : AbelianInvariants k) [IsAlgClosed k]

namespace RowData
variable {R d} (G : RowData R d)
variable {r : ℕ} [Fact r.Prime] [CharP k r]

include r in
theorem scalar_injective (a : C) {n : ℕ} (unit : (n : k) ≠ 0) :
    Function.Injective (G.ordinary.pull (L := a) (n • 1) rfl) := by
  have := G.V.commutative
  have aux (f : G.V.X ⟶ G.V.X) (h : f = (𝟙 G.V.X)^n) {b : C}
      (i : (Scheme.Modules.pullback f.left).obj (G.Q.rep a) ≅ G.Q.rep b) :
      Function.Injective (FirstPull.induced (Over.w f) (alongSection i)) := by
    subst f
    exact FirstPull.multiplication_injective (r := r) unit (G.Q.line a) i
  exact aux _ (G.V.scalar_matrix n)
    (G.Q.normalIso OddCohomology.identity_rat (G.system.fixed (n • 1))
      (G.system.classes (n • 1) a))

end RowData
end
end ACSP.Arithmetic.Dihedral
