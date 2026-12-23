import ACSP.DihedralRowModel

/-! # Restriction detects nonzero H¹ and hence vanishing of H⁰ by the index theorem -/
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


theorem product_vanish {U : PullbackSpaces B k} (G : ProductModel R U d)
    (law : AbelianLaws d) (nonzero : Nontrivial (U.space R.bundle)) :
    Subsingleton (Sections G.X.hom (G.Q.rep R.bundle) ⊤) := by
  have nz : Nontrivial (sheafGroup G.X.hom (G.Q.rep R.bundle) 1) :=
    (G.first R.bundle).symm.toEquiv.nontrivial
  have v : Subsingleton (sheafCohomology (G.Q.rep R.bundle) 0) := by
    rw [G.bundle] at nz ⊢
    have n : Nontrivial (sheafGroup G.X.hom
        (G.Q.rep ((1:ℕ) • geometricLine G.p G.P G.Q G.a G.t)) 1) := by
      rw [one_smul]
      exact nz
    have w := (geometric_dimension G.p G.prod G.P G.Q G.S G.sep G.t law G.one
      G.principal 1 Nat.one_pos n).2 0 Nat.zero_ne_one
    rw [one_smul] at w
    exact w
  let e := pushforwardZero (𝟙 G.X.left) (G.Q.rep R.bundle)
  exact ⟨fun x y => e.injective (v.elim (e x) (e y))⟩

namespace RowData
variable {R d} (G : RowData R d)
variable (law : AbelianLaws d) (D₀ : DivisorRestriction k (G.ordinary.space R.bundle) k)

include law D₀ in
theorem vanishing : Subsingleton (Sections G.V.X.hom (G.Q.rep R.bundle) ⊤) := by
  have h := D₀.restrict_bijective.2
  obtain ⟨x,hx⟩ := h 1
  have ne : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact zero_ne_one hx
  exact product_vanish R d G.model law ⟨x,0,ne⟩

end RowData
end
end ACSP.Arithmetic.Dihedral
