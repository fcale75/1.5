import ACSP.NormalizedPolarSquare

/-! # Polynomial continuation of Riemann–Roch from ample classes -/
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

open Polynomial (eval_pow)

theorem pull_euler_square (rr : ampleRR D) (deg : dilation X)
    (h a : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (g : X ⟶ X) [IsMonHom g] (fac : g ≫ D.polar h = D.polar a) :
    Euler.chi P (P.pullClass P g.left h)^2 = (degree (D.polar a).left : ℤ)^2 := by
  by_cases fin : IsFinite g.left
  · rw [rr _ (ample_finite_pull P P g.left h pr.1),pull_degree_square D h a pr g fac,Nat.cast_pow]
  have z : degree g.left = 0 := by
    by_contra ne
    exact fin (of_nonzero ne).1
  rw [zero_of_nonfinite P S (all_homogeneous D rr deg h pr.1) h pr.1 g fin,
    ← degree_normalization D h a pr g fac,z,Nat.cast_zero]

theorem continue_square (rr : ampleRR D) (deg : dilation X)
    (h a : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (g : X ⟶ X) [IsMonHom g] (fac : g ≫ D.polar h = D.polar a) :
    Euler.chi P (P.pullClass P g.left h)^2 = (Euler.chi P a ^ 2)^2 := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := PrimeProduct.commutes X 2
  obtain ⟨m,large⟩ := large_ample P h a pr.1
  obtain ⟨p,hp⟩ := pull_family P P S ⟨_,pr.1⟩ h (𝟙 X) g
  obtain ⟨q,hq⟩ := euler_line (P := P) ⟨_,pr.1⟩ h a
  have e : p^2 = (q^2)^2 := by
    apply agree_large m
    intro n hn
    rw [eval_pow,hp,eval_pow,eval_pow,hq]
    let u : X ⟶ X := (𝟙 X)^n * g
    have hu : IsMonHom u := by
      apply hom_of_origin
      rw [show u = (𝟙 X)^n * g from rfl,comp_mul,comp_pow,Category.comp_id,one_pow,one_comp,
        _root_.one_mul]
    have act : u ≫ D.polar h = D.polar (n • h + a) := by
      unfold u
      rw [mul_comp,fac,polar_sum,polar_times]
    have t := pull_euler_square D rr deg h _ pr u act
    rw [← rr _ (large n hn)] at t
    exact_mod_cast t
  have w := congrArg (fun r : Polynomial ℝ => r.eval (0:ℝ)) e
  change (p^2).eval (0:ℝ) = ((q^2)^2).eval (0:ℝ) at w
  rw [eval_pow,eval_pow,eval_pow,← Nat.cast_zero (R := ℝ),hp,hq,zero_smul,zero_add,
    pow_zero,_root_.one_mul] at w
  exact_mod_cast w

theorem principal_rr (rr : ampleRR D) (deg : dilation X)
    (h : A) (pr : (invariants k).principal (X := X) (P.rep h)) (a : A) :
    Euler.chi P a ^ 2 = (degree (D.polar a).left : ℤ) := by
  obtain ⟨g,hg,fac⟩ := polar_factor D h a pr
  exact (sq_eq_sq₀ (sq_nonneg _) (Nat.cast_nonneg _)).mp
    ((continue_square D rr deg h a pr g fac).symm.trans (pull_euler_square D rr deg h a pr g fac))

end
end ACSP.Polarization.Snapper
