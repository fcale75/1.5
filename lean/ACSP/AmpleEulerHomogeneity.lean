import ACSP.AmpleEulerSquares

/-! # Homogeneity of Euler characteristic from the ample case -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a
open FiniteDegree Inversion Arithmetic.HamiltonSplit TateQuotient CurveMap
variable [CharP k 2]

attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral DualVariety.groupW
variable {P} {S : PicardProducts X} (D : DualVariety P S)

open Polynomial

theorem euler_line (projective : HasAmple X) (a b : A) :
    ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (Euler.chi P (n • a + b) : ℝ) := by
  obtain ⟨r,e⟩ := all_directions P projective a
  exact polynomial_of_difference _ r
    (by funext n; rw [delta_along a b (Euler.chi P),e]; rfl)

theorem ample_homogeneous (rr : ampleRR D) (deg : dilation X)
    (a : A) (amp : ample (P.rep a)) (n : ℕ) :
    Euler.chi P (n • a) = Euler.chi P a * (n:ℤ) ^ numericalDimension X := by
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ a 0
  simp only [add_zero] at hp
  have z : p.eval 1 = (Euler.chi P a : ℝ) := by simpa using hp 1
  have e : p = C (Euler.chi P a : ℝ) * Polynomial.X ^ numericalDimension X := by
    apply square_homogeneous _ _ z
    intro t ht
    rw [hp]
    exact_mod_cast ample_square_power D rr deg a amp t ht
  have t := hp n
  rw [e,eval_mul,eval_C,eval_pow,eval_X] at t
  exact_mod_cast t.symm

theorem all_homogeneous (rr : ampleRR D) (deg : dilation X) (h : A) (amp : ample (P.rep h)) :
    homogeneous P := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  intro a n
  obtain ⟨m,large⟩ := large_ample P h a amp
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ (n • h) (n • a)
  obtain ⟨q,hq⟩ := euler_line (P := P) ⟨_,amp⟩ h a
  have e : p = q * C ((n:ℝ)^numericalDimension X) := by
    apply agree_large m
    intro t ht
    rw [hp,eval_mul,eval_C,hq,smul_comm t n h,← nsmul_add]
    exact_mod_cast ample_homogeneous D rr deg _ (large t ht) n
  have t := hp 0
  rw [e,eval_mul,eval_C,hq,zero_smul,zero_add,zero_smul,zero_add] at t
  exact_mod_cast t.symm

end
end ACSP.Polarization.Snapper
