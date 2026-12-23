import ACSP.DihedralFiberProduct

/-! # Multiplying by the sections from the extra coordinates -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X : Scheme.{0}} {k : Type} [Field k]
    {z : Spec (CommRingCat.of k) ⟶ X} {U : X.Opens} {K N L : X.Modules}
variable {C : Type} [AddCommGroup C] (Q : PicardSystem X C)

theorem multiply_many {I : Type} (a : I → C) (b : C) (u : Finset I)
    (x : Γ(Q.rep b,⊤)) (hx : (LocalFrameMap.pull z (Q.rep b)).app ⊤ x ≠ 0)
    (good : ∀ i, ∃ s : Γ(Q.rep (a i),⊤),
      (LocalFrameMap.pull z (Q.rep (a i))).app ⊤ s ≠ 0) :
    ∃ t : Q.rep b ⟶ Q.rep (b + ∑ i ∈ u, a i),
      (LocalFrameMap.pull z (Q.rep (b + ∑ i ∈ u, a i))).app ⊤ (t.app ⊤ x) ≠ 0 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact ⟨𝟙 _,hx⟩
  | @insert i u hi ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs⟩ := good i
    rw [Finset.sum_insert hi,add_comm (a i),← add_assoc]
    let T := Q.product (b + ∑ j ∈ u, a j) (a i)
    exact ⟨t ≫ times T s,times_nonzero T (Q.line _) (Q.line _) ht hs⟩

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
