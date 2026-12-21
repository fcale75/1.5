import ACSP.IntegralRowBounds
import ACSP.IntegralRowDeterminant

/-! # A uniform lower bound outside the isotropic cone -/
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

theorem short_orthogonal :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : X) z w, (∀ i, |integralMap (f g) z i| < r) →
      (∀ i, |integralMap (f g) w i| < r) → P z w = 0 := by
  obtain ⟨S,fin,h⟩ := bounded B I d 1 zero_lt_one
  let s : J := Classical.arbitrary _
  let a := B.toLocal (σ s)
  let Z := a '' (S \ {0})
  have closed : IsClosed Z := (fin.sdiff.image a).isClosed
  let q := sample B I d s
  have ct : Continuous q := sample_ct B I d s
  have zero : q 0 = 0 := by simp [q,sample,hermitian]
  have good : q 0 ∈ Zᶜ := by
    rw [zero]
    rintro ⟨x,⟨_,nx⟩,hx⟩
    exact nx (a.injective (hx.trans (map_zero a).symm))
  obtain ⟨r,hr,le⟩ := Metric.isOpen_iff.mp (closed.isOpen_compl.preimage ct) 0 good
  refine ⟨min r 1,lt_min hr zero_lt_one,fun g z w hz hw => ?_⟩
  by_contra nz
  have small (x : T → ℤ) (hx : ∀ i, |integralMap (f g) x i| < min r 1) :
      ‖integralMap (f g) x‖ < r := by
    rw [pi_norm_lt_iff hr]
    exact fun i => (Real.norm_eq_abs _).trans_lt ((hx i).trans_le (min_le_left _ _))
  have ball : (integralMap (f g) z,integralMap (f g) w) ∈ Metric.ball (0 : W) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (small z hz) (small w hw)
  exact le ball ⟨P z w,⟨h g z w (fun i => (hz i).trans_le (min_le_right _ _))
    (fun i => (hw i).trans_le (min_le_right _ _)),nz⟩,(sample_eq B I d s g z w).symm⟩

theorem minimum :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : X) z, P z z ≠ 0 → ∃ i, r ≤ |integralMap (f g) z i| := by
  obtain ⟨r,hr,a⟩ := short_orthogonal B I d
  refine ⟨r,hr,fun g z nz => ?_⟩
  by_contra! small
  exact nz (a g z z small small)

variable [DecidableEq I] [Nonempty I]

theorem anisotropic_generated (ha : B.a = -1) (hb : B.b = -1)
    (conn : ConnectedSpace X)
    (an : ∀ x, x ≠ 0 → (B.hermitian d).h x x ≠ 0) :
    Generated (FiniteIsometries.diagonal B d) := by
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  obtain ⟨r,hr,h⟩ := minimum B I d
  apply generated B I d ha hb
  apply ShortCover.finite_generation P (regular B d u (fun i => axes B I i) (faithful B I))
    f hr (show (0 : ℝ) < 1 from zero_lt_one) _ (fun g => (volume B I d hd g).le)
    _ (motion_continuous B I d) (stable B I d) (bounded B I d)
  · intro g he
    have hv := volume B I d hd g
    rw [he,abs_zero] at hv
    exact zero_ne_one hv
  intro g z nz
  exact h g z (an _ ((map_ne_zero_iff u (faithful B I)).mpr nz))

end
end ACSP.Arithmetic.IntegralRows
