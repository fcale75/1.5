import ACSP.IntegralRowAction
import ACSP.IntegralRowValues

/-! # Pairings of short lattice vectors in all real coordinates -/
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

def sample (s : J) (z : W) : B.Local (σ s) :=
  ((B.localModel (σ s)).hermitian (localDiagonal d (σ s))).h (C z.1 s) (C z.2 s)

omit [Fintype I] in
theorem component_ct (s : J) : Continuous (fun x => C x s) := by
  apply continuous_pi
  intro i
  have ct : Continuous (fun x : T → ℝ => fun k : Fin 4 =>
      transform F (fun j => x (i,k,j)) s) :=
    continuous_pi fun k => (continuous_apply s).comp
      ((transform F).toContinuousLinearEquiv.continuous.comp
       (continuous_pi fun j => continuous_apply (i,k,j)))
  exact (RealIsometries.chart B (σ s)).symm.continuous.comp ct

theorem sample_ct (s : J) : Continuous (sample B I d s) :=
  LocalIsometry.form_ct (B.localModel (σ s)) (localDiagonal d (σ s))
    ((component_ct B I s).comp continuous_fst) ((component_ct B I s).comp continuous_snd)

theorem sample_eq (s : J) (g : X) (v w : T → ℤ) :
    sample B I d s (integralMap (f g) v,integralMap (f g) w) =
      B.toLocal (σ s) (P v w) := by
  simp only [sample,motion_integer]
  exact ((LocalIsometry.model _ _ (g (σ s))).property _ _).trans (B.local_form d (σ s) _ _)

omit [Fintype I] in
theorem coordinates_eq (s : J) (x : D) (k : Fin 4) :
    RealIsometries.chart B (σ s) (B.toLocal (σ s) x) k =
      σ s (B.vector.symm x k) := by
  have e : B.toLocal (σ s) x = (B.localModel (σ s)).vector
      (fun i => σ s (B.vector.symm x i)) := by
    rw [← local_vector,LinearEquiv.apply_symm_apply]
  rw [e]
  exact congrFun ((B.localModel (σ s)).vector.symm_apply_apply _) k

theorem bounded (r : ℝ) (hr : 0 < r) :
    ∃ S : Set D, S.Finite ∧ ∀ g : X, ∀ v w,
      (∀ i, |integralMap (f g) v i| < r) → (∀ i, |integralMap (f g) w i| < r) →
        P v w ∈ S := by
  let K := Metric.closedBall (0 : T → ℝ) r
  have cp : IsCompact K := isCompact_closedBall _ _
  have bound (s : J) (k : Fin 4) :
      ∃ m : ℝ, ∀ z ∈ K ×ˢ K, |RealIsometries.chart B (σ s) (sample B I d s z) k| ≤ m := by
    have ct := ((continuous_apply k).comp
      ((RealIsometries.chart B (σ s)).continuous.comp (sample_ct B I d s))).abs
    obtain ⟨m,h⟩ := (cp.prod cp).bddAbove_image ct.continuousOn
    exact ⟨m,fun z hz => h ⟨z,hz,rfl⟩⟩
  choose m hm using bound
  obtain ⟨S,fin,h⟩ := finite_values B P m
  refine ⟨S,fin,fun g v w a b => h v w fun s k => ?_⟩
  have mem (z : T → ℝ) (hz : ∀ j, |z j| < r) : z ∈ K := by
    apply Metric.ball_subset_closedBall
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    simpa only [Real.norm_eq_abs] using hz
  have le := hm s k (integralMap (f g) v,integralMap (f g) w) ⟨mem _ a,mem _ b⟩
  rw [sample_eq,coordinates_eq] at le
  exact le

end
end ACSP.Arithmetic.IntegralRows
