import MonomialScale
import SquareHomogeneity
import ACSP.EulerAmpleBounds
import ACSP.ReverseAmple

/-! # Scaling on a symmetric ample ray without Riemann–Roch on the quotient -/
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree Snapper
noncomputable section
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} (D : DualVariety P S) (T : PicardProducts Y)
    (cx : ClassicalCohomology X) (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (odd : Odd (degree f.left))

include D T cx odd in
theorem symmetric_scale (h : B) (amp : ample (Q.rep h))
    (sym : Q.pullClass Q (inverseMap Y) h = h)
    (nz : chi P (Q.pullClass P f.left h) ≠ 0) :
    chi P (Q.pullClass P f.left h) = (degree f.left : ℤ) * chi Q h := by
  let u := Q.pullClass P f.left
  have am := ample_finite_pull Q P f.left h amp
  have van := source_vanishing P cx _ am nz
  obtain ⟨r,hr⟩ := source_monomial P S D cx _ am nz
  obtain ⟨s,hs⟩ := symmetric_monomial Q T h amp sym (image_vanishing P Q f odd h van)
  have fy := Finiteness.line_finite Y amp
  obtain ⟨j,hj,bounds⟩ := ample_bounds P Q f cx.finite fy h amp
  rw [map_nsmul] at bounds
  have up := ample_power P _ am j hj
  have nz' : chi P (j • u h) ≠ 0 := by
    rw [hr]
    exact mul_ne_zero nz (by positivity)
  have vu := source_vanishing P cx _ up nz'
  have vd := image_vanishing P Q f odd (j • h) (by rw [map_nsmul]; exact vu)
  have test (a : ℤ) (m : ℕ) (n : ℕ) :
      a * ((n*j:ℕ):ℤ)^m = a * (j:ℤ)^m * (n:ℤ)^m := by
    rw [Nat.cast_mul,mul_pow]
    ring
  have e := monomial_scale P Q cx.finite fy _ _ _ bounds nz' vu vd
    (r := r) (s := s) (fun n => by rw [smul_smul,hr,hr,test])
      (fun n => by rw [smul_smul,hs,hs,test])
  obtain ⟨eq,rfl⟩ := e
  rw [hr,hs,← _root_.mul_assoc] at eq
  exact mul_right_cancel₀ (by positivity : (j:ℤ)^r ≠ 0) eq

end
end ACSP.Polarization.Euler
#print axioms ACSP.Polarization.Euler.symmetric_scale
