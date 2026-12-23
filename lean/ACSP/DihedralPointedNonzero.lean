import ACSP.DihedralBetaInjection

/-! # A plane of classes vanishing at the origin forces a nonzero ordinary class -/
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


omit [IsAlgClosed k] in
theorem plane_nonzero {U W : PullbackSpaces B k} {H : Type} [AddCommGroup H] [Module k H]
    (E : OriginSequence U W R.bundle H) (P : W.space R.bundle ≃ₗ[k] k × k) :
    Nontrivial (U.space R.bundle) := by
  by_contra! h
  have sur : Function.Surjective E.connect := by
    intro x
    have m : x ∈ E.forget.ker := LinearMap.mem_ker.mpr (h.elim _ _)
    rw [E.middle] at m
    exact m
  have onto : Function.Surjective (P.toLinearMap.comp E.connect) := P.surjective.comp sur
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  simp [Module.finrank_prod] at le

namespace RowData
variable {R d} (G : RowData R d)
theorem zero_evaluation (law : AbelianLaws d) (P : G.pointed.space R.bundle ≃ₗ[k] k × k)
    (x : Sections G.V.X.hom (G.Q.rep R.bundle) ⊤) :
    (G.system.origin R.bundle).ev x = 0 := by
  have zero := product_vanish R d G.model law
    (plane_nonzero R (G.system.origin R.bundle) P)
  rw [zero.elim x 0,map_zero]

end RowData
end
end ACSP.Arithmetic.Dihedral
