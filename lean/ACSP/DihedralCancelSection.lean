import ACSP.DihedralConstantValue

/-! # Removing an effective point from a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X : Scheme.{0}} {k : Type} [Field k]
    {z : Spec (CommRingCat.of k) ⟶ X} {U : X.Opens} {K N L : X.Modules}
open CategoryTheory.Limits hiding pullback
variable {C : Type} [AddCommGroup C] (Q : PicardSystem X C)
    [AlgebraicGeometry.IsIntegral X] {a : C}
    {s : Γ(Q.rep a,⊤)} (cut : CutsOut (L := Q.rep a) s z)

include cut in
theorem cancel_section (nd : ¬ IsDominant z) (b : C)
    (test : ∀ y : Γ(Q.rep (b+a),⊤),
      (LocalFrameMap.pull z (Q.rep (b+a))).app ⊤ y = 0 → y = 0)
    (x : Γ(Q.rep b,⊤)) : x = 0 := by
  let i := Iso.refl ((pullback z).obj (Q.rep (b+a)))
  let j := twistedKernel (Q.product b a) cut i (Q.line a) nd (Q.line b)
  let r := alongSection i
  let t := j.hom ≫ kernel.ι r
  have eq : t ≫ r = 0 := by unfold t; rw [Category.assoc,kernel.condition,comp_zero]
  apply DivisorSequence.top_injective t
  rw [map_zero]
  apply test
  rw [← along_refl]
  change (t ≫ r).app ⊤ x = 0
  rw [eq]
  rfl

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
