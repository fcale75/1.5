import OriginExternal

/-! # The Euler polynomial on a product

The identity for ample factors determines the whole polynomial, even
when neither factor of the original class is ample.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Polynomial Inversion.Index
noncomputable section
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    {T : Type} [AddCommGroup T] (R : PicardSystem Z.left T)


variable [CharP k 2]

theorem external_polynomial (u : Y ⟶ X) (v : Y ⟶ Z)
    (sq : IsPullback u.left v.left X.hom Z.hom) (proj : HasAmple Y)
    (a h : A) (b k' : T) (ah : ample (P.rep h)) (ak : ample (R.rep k'))
    (l r p : Polynomial ℝ)
    (hl : ∀ n : ℕ, l.eval (n:ℝ) = (chi P (n • h + a) : ℝ))
    (hr : ∀ n : ℕ, r.eval (n:ℝ) = (chi R (n • k' + b) : ℝ))
    (hp : ∀ n : ℕ, p.eval (n:ℝ) =
      (chi Q (P.pullClass Q u.left (n • h + a) + R.pullClass Q v.left (n • k' + b)) : ℝ)) :
    p = l * r := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := QuasiCompact.compactSpace_of_compactSpace Z.hom
  obtain ⟨i,hi⟩ := large_ample P h a ah
  obtain ⟨j,hj⟩ := large_ample R k' b ak
  apply agree_large (max i j)
  intro n hn
  rw [eval_mul,hp,hl,hr,chi_external_ample P Q R u v sq _ _ (hi n (by omega))
    (hj n (by omega)) proj,Int.cast_mul]

theorem product_roots (p l r : Polynomial ℝ) (d : ℕ) (nd : d ≠ 0)
    (nz : p.eval 0 ≠ 0) (e : C (d:ℝ) * p = l * r) :
    l.eval 0 ≠ 0 ∧ r.eval 0 ≠ 0 ∧ positiveRoots p = positiveRoots l + positiveRoots r := by
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast nd
  have t : (l*r).eval 0 ≠ 0 := by rw [← e,eval_mul,eval_C]; exact mul_ne_zero dn nz
  have nn : l*r ≠ 0 := fun h => t (by rw [h,eval_zero])
  rw [eval_mul] at t
  refine ⟨left_ne_zero_of_mul t,right_ne_zero_of_mul t,?_⟩
  unfold positiveRoots
  rw [← roots_C_mul p dn,e,roots_mul nn,Multiset.filter_add,Multiset.card_add]

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.external_polynomial
