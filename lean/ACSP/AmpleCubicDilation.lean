import ACSP.OddDegreeCubic

/-! # Interpolation from odd powers to every multiplication map on the cubic -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat Classical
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

open HamiltonCurve CategoryTheory.Limits


open Polynomial

theorem odd_interpolation (p : Polynomial ℝ) (nz : p.eval 1 ≠ 0)
    (h : ∀ n : ℕ, Odd n → p.eval (n:ℝ) ≠ 0 → p.eval (n:ℝ)^2 = (n:ℝ)^2) :
    p^2 = Polynomial.X^2 := by
  have e : p * (p^2 - Polynomial.X^2) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => ((2*n+1:ℕ):ℝ)) := by
      intro a b eq
      have t := Nat.cast_injective (R := ℝ) eq
      omega
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_mul,eval_sub,eval_pow,eval_X,eval_zero]
    by_cases z : p.eval ((2*n+1:ℕ):ℝ) = 0
    · rw [z,zero_mul]
    rw [h _ ⟨n,rfl⟩ z,sub_self,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (fun z => nz (by rw [z,eval_zero])))

theorem cubic_dilation (u : Multiplicative (HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) (rr : ampleRR D) (h : A)
    (pr : (invariants k).principal (X := X) (P.rep h)) (dim : numericalDimension X = 1) :
    dilation X := by
  have := PrimeProduct.commutes X 2
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,pr.1⟩ h 0
  simp only [add_zero] at hp
  have e (n : ℕ) (pos : 0 < n) :
      p.eval (n:ℝ)^2 = (degree ((𝟙 X)^n : X ⟶ X).left : ℝ) := by
    have := power_hom (X := X) n
    have t := rr _ (ample_power P _ pr.1 n pos)
    rw [← degree_normalization D h _ pr _ (polar_times D h n).symm] at t
    rw [hp]
    exact_mod_cast t
  have nz : p.eval 1 ≠ 0 := by
    have t := e 1 (by decide)
    rw [Nat.cast_one,pow_one,Over.id_left,degree_iso,Nat.cast_one] at t
    exact fun z => by rw [z] at t; norm_num at t
  have id : p^2 = Polynomial.X^2 := by
    apply odd_interpolation p nz
    intro n odd nonzero
    have ne : degree ((𝟙 X)^n : X ⟶ X).left ≠ 0 := by
      intro z
      have t := e n odd.pos
      rw [z,Nat.cast_zero] at t
      exact nonzero (sq_eq_zero_iff.mp t)
    rw [e n odd.pos,odd_degree u n odd ne,Nat.cast_pow]
  intro n pos
  have eq := e n pos
  rw [← eval_pow,id,eval_pow,eval_X] at eq
  rw [dim,pow_one]
  exact_mod_cast eq.symm

end
end ACSP.Polarization.Snapper
