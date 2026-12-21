import ACSP.IntegralRowMinimum
import ACSP.HoroballHeights

/-! # Truncating at short isotropic lattice vectors -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index SmallVector
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
local notation "σ" => real (integralBasis F)
local notation "V" => space B I
local notation "u" => embed B I
variable [Fintype I] (d : I → Fˣ)
local notation "X" => RealIsometries.full B d
local notation "C" => changeBasis B I
local notation "P" => pairing B d u
open scoped Classical
local notation "W" => ((T → ℝ) × (T → ℝ))
local notation "f" => motion B I d

theorem short_finite (g : X) {r : ℝ} (hr : 0 < r) :
    {z | ∀ i, |integralMap (f g) z i| < r}.Finite := by
  have inv (z : T → ℤ) :
      f g⁻¹ (integralMap (f g) z) = (fun j => (z j : ℝ)) := by
    apply (C).injective
    funext s
    rw [motion_apply,motion_integer,change_integer,← LocalIsometry.act_mul]
    change LocalIsometry.act ((g⁻¹*g) (σ s)) _ = _
    rw [inv_mul_cancel]
    rfl
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : T → ℝ) r).exists_bound_of_continuousOn
    (f g⁻¹).continuous_of_finiteDimensional.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let A := Set.Icc (-(n : ℤ)) (n : ℤ)
  have : Finite A := Set.finite_Icc _ _
  refine (Set.finite_range (fun z : T → A => fun i => (z i).val)).subset ?_
  intro z hz
  have m : integralMap (f g) z ∈ Metric.closedBall 0 r := by
    apply Metric.ball_subset_closedBall
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    exact fun i => (Real.norm_eq_abs _).trans_lt (hz i)
  have a := (hM _ m).trans hn.le
  rw [inv] at a
  have b (i) : -(n : ℤ) ≤ z i ∧ z i ≤ (n : ℤ) := by
    have c := (norm_le_pi_norm (fun j => (z j : ℝ)) i).trans a
    rw [Real.norm_eq_abs,abs_le] at c
    exact_mod_cast c
  exact ⟨fun i => ⟨z i,b i⟩,rfl⟩

theorem origin (z : T → ℤ) (hz : ∀ i, |integralMap (f 1) z i| < 1) : z = 0 := by
  have h : integralMap (f 1) z = (fun i => (z i : ℝ)) := by
    apply (C).injective
    funext s
    rw [motion_integer,change_integer]
    rfl
  rw [h] at hz
  funext i
  have a : |(z i : ℝ)| < 1 := hz i
  have small : |z i| < 1 := by exact_mod_cast a
  rw [abs_lt] at small
  change z i = 0
  omega

abbrev nullVectors := {z : T → ℤ // z ≠ 0 ∧ P z z = 0}

def height (q : (T → ℝ) → ℝ) (z : nullVectors B I d) (g : X) :=
  q (integralMap (f g) z.val)

theorem height_ct [DecidableEq I] (q : (T → ℝ) → ℝ) (ct : Continuous q)
    (z : nullVectors B I d) : Continuous (height B I d q z) :=
  ct.comp (continuous_pi (motion_continuous B I d z.val))

theorem height_stable [DecidableEq I] (q : (T → ℝ) → ℝ) (r : ℝ)
    (k : ShortCover.isometries P) (g : Horoball.thick (height B I d q) r) :
    ∃ h : Horoball.thick (height B I d q) r, ∀ z,
      integralMap (f h.val) (k.val z) = integralMap (f g.val) z := by
  obtain ⟨h,eq⟩ := stable B I d k g.val
  refine ⟨⟨h,?_⟩,eq⟩
  rintro ⟨w,nw,zero⟩
  obtain ⟨z,rfl⟩ := k.val.surjective w
  have nz := (map_ne_zero_iff _ k.val.injective).mp nw
  have zz : P z z = 0 := (k.property z z).symm.trans zero
  change r ≤ q (integralMap (f h) (k.val z))
  rw [eq]
  exact g.property ⟨z,nz,zz⟩

end
end ACSP.Arithmetic.IntegralRows
