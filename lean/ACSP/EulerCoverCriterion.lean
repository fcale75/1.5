import ACSP.EulerPullSquare

namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

open Euler

include D in
theorem DualVariety.nonzero_multiple (cx : ClassicalCohomology X)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (m : ℕ) (pos : 0 < m) : ∃ n : ℕ, chi P (n • m • a) ≠ 0 := by
  obtain ⟨p,hp⟩ := cx.polynomial P a pr.1 0
  have one : p.eval 1 ≠ 0 := by
    have := D.principal_iso a pr
    have : IsIso (D.polar a).left := (Over.forget _).map_isIso (D.polar a)
    have rr := cx.rr P S D a
    rw [degree_iso,Nat.cast_one] at rr
    have e := hp 1
    rw [Nat.cast_one,one_smul,add_zero] at e
    rw [e,Ne,Int.cast_eq_zero]
    intro z
    rw [z] at rr
    norm_num at rr
  obtain ⟨n,ne⟩ := nonzero_progression p one m pos
  rw [hp,add_zero,Ne,Int.cast_eq_zero] at ne
  exact ⟨n,by rw [smul_smul]; exact ne⟩

include D E in
/-- To establish scaling for every line bundle it is enough to bound
the sections of powers of some ample multiple, with a fixed shift. -/
theorem DualVariety.scale_by_section_bounds (cx : ClassicalCohomology X)
    (cy : ClassicalCohomology Y) (f : X ⟶ Y) [IsFinite f.left] [Surjective f.left]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (h : B) (amp : ample (Q.rep h)) (m : ℕ) (hm : 0 < m)
    (pull : Q.pullClass P f.left h = m • a)
    (bound : ∃ j : ℕ, 0 < j ∧
      sectionBounds P Q (Q.pullClass P f.left (j • h)) (j • h) (degree f.left))
    (b : B) : chi P (Q.pullClass P f.left b) = degree f.left * chi Q b := by
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  obtain ⟨c,sq⟩ := D.square_multiplier E cx cy dim f
  obtain ⟨j,hj,bd⟩ := bound
  have up := ample_power Q _ amp j hj
  refine scale_of_sections P Q cx cy (Q.pullClass P f.left) (j • h) up
    (ample_finite_pull Q P f.left _ up) c sq _ bd ?_ b
  rw [map_nsmul,pull,smul_smul]
  exact D.nonzero_multiple cx a pr _ (Nat.mul_pos hj hm)

end
end ACSP.Polarization
