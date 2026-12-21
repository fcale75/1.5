import ACSP.IntegralNullHeight

/-! # A small negative coordinate controls every coordinate on the null cone -/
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
variable (s : Free.ChooseBasisIndex ℤ (𝓞 F)) (i : I)
local notation "A" => B.localModel (σ s)
local notation "N" => nullVectors B I d
local notation "H" => B.hermitian d
local notation "D₀" => localDiagonal d (σ s)
open RealIsometries LocalIsometry
local notation "q" => axisNorm B I s i
local notation "l" => height B I d q

omit [Fintype I] in
theorem axis_scale (r : ℝ) (x : T → ℝ) : q (r • x) = r^2 * q x := by
  simp only [axisNorm,map_smul,Pi.smul_apply,norm_scale]

theorem null_scale (r : ℝ) (x : T → ℝ) (hx : sample B I d s (x,x) = 0) :
    sample B I d s (r • x,r • x) = 0 := by
  let v := C x s
  have e : C (r • x) s = algebraMap ℝ (B.Local (σ s)) r • v := by
    rw [map_smul,Pi.smul_apply]
    funext j
    exact Algebra.smul_def r (v j)
  unfold sample at hx ⊢
  simp only at hx ⊢
  rw [e,Form.mul,Form.mul_right]
  change ((A).hermitian D₀).h v v = 0 at hx
  rw [hx,zero_mul,mul_zero]

variable [Subsingleton (Free.ChooseBasisIndex ℤ (𝓞 F))]

theorem axis_small (hd : B.definite) (pos : ∀ j, j ≠ i → 0 < (D₀ j).val)
    (b : ℝ) (pb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : N) g, l z g ≤ r → ∀ j, |integralMap (f g) z.val j| < b := by
  let S := Metric.sphere (0 : T → ℝ) b ∩ {x | sample B I d s (x,x) = 0}
  have cp : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_eq
    ((sample_ct B I d s).comp (continuous_id.prodMk continuous_id)) continuous_const)
  have good : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, r < q y := by
    by_cases e : S.Nonempty
    · obtain ⟨x,hx,m⟩ := cp.exists_isMinOn e (axis_continuous B I s i).continuousOn
      have nx : C x s ≠ 0 := by
        intro h
        have eq : x = 0 := by
          apply (C).injective
          rw [map_zero]
          funext t
          rw [Subsingleton.elim t s]
          exact h
        have a : dist x 0 = b := hx.1
        rw [eq,dist_self] at a
        exact pb.ne a
      have p : 0 < q x := norm_positive A (hd _).1 (hd _).2 _
        (null_axis A D₀ (hd _).1 (hd _).2 i pos _ nx hx.2)
      exact ⟨q x / 2,half_pos p,fun y hy => (half_lt_self p).trans_le (m hy)⟩
    exact ⟨1,zero_lt_one,fun y hy => (e ⟨y,hy⟩).elim⟩
  obtain ⟨r,hr,h⟩ := good
  refine ⟨r,hr,fun z g hz j => ?_⟩
  let x := integralMap (f g) z.val
  suffices a : ‖x‖ < b from (Real.norm_eq_abs _).symm.trans_lt ((norm_le_pi_norm x j).trans_lt a)
  by_contra! large
  have pn := pb.trans_le large
  let t := b / ‖x‖
  have pt : 0 < t := div_pos pb pn
  have le : t ≤ 1 := (div_le_one pn).mpr large
  have mem : t • x ∈ S := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pt]
      exact div_mul_cancel₀ b pn.ne'
    apply null_scale
    exact (sample_eq B I d s g z.val z.val).trans
      ((congrArg (B.toLocal (σ s)) z.property.2).trans (map_zero _))
  have lt := h _ mem
  rw [axis_scale] at lt
  exact lt.not_ge ((mul_le_mul_of_nonneg_left hz (sq_nonneg t)).trans
    (mul_le_of_le_one_left hr.le (pow_le_one₀ pt.le le)))

end
end ACSP.Arithmetic.IntegralRows
