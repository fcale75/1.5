import IndexHomogeneous

/-! # Vanishing for an ample symmetric line bundle

Choose a large odd n. On pulling back by [n] one obtains the n²-th
power, and the trace splits the pullback in characteristic two.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW



include S in
theorem ample_trace (dg : dilation X) (a : A)
    (amp : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a)
    (i : ℕ) (hi : i ≠ 0) : Subsingleton (sheafCohomology (P.rep a) i) := by
  have := PrimeProduct.commutes X 2
  obtain ⟨m,hm⟩ := eventually_atTop.1 (serre_vanishing P a amp)
  let j : OddIndex := ⟨2*m+1,⟨m,rfl⟩⟩
  let f := (𝟙 X)^j.n
  have et := SquareZero.odd_etale_reduced X
  have : Etale f.left := et j.n j.odd
  obtain ⟨fin,sur⟩ := multiplication_cover et j
  have odd : Odd (degree f.left) := by
    rw [show degree f.left = _ from dg j.n j.odd.pos]
    exact j.odd.pow.pow
  apply trace_descent f odd P P
  rw [show P.pullClass P f.left a = j.n ^ 2 • a from
    DualVariety.pull_symmetric_multiple (S := S) a sym j.n]
  exact hm _ (by change m ≤ (2*m+1)^2; nlinarith) i hi

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.ample_trace
