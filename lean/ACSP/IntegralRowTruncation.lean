import ACSP.IntegralRowThick

/-! # A criterion for finite generation in the presence of isotropic lines -/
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

variable [DecidableEq I] (q : (I × Fin 4 × Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) → ℝ)
local notation "N" => nullVectors B I d
local notation "l" => height B I d q

omit [DecidableEq I] in
theorem lower_on_thick (ct : Continuous q) (zero : q 0 = 0) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ g : Horoball.thick l r, ∀ z, z ≠ 0 →
      ∃ i, b ≤ |integralMap (f g.val) z i| := by
  obtain ⟨a,ha,h⟩ := minimum B I d
  have op : IsOpen {x | q x < r} := isOpen_lt ct continuous_const
  have mem : (0 : T → ℝ) ∈ {x | q x < r} := zero.trans_lt hr
  obtain ⟨c,hc,le⟩ := Metric.isOpen_iff.mp op 0 mem
  refine ⟨min a c,lt_min ha hc,fun g z nz => ?_⟩
  by_cases iso : P z z = 0
  · by_contra! small
    have m : integralMap (f g.val) z ∈ Metric.ball 0 c := by
      rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hc]
      exact fun i => (Real.norm_eq_abs _).trans_lt ((small i).trans_le (min_le_right _ _))
    exact (g.property ⟨z,nz,iso⟩).not_gt (le m)
  obtain ⟨i,hi⟩ := h g.val z iso
  exact ⟨i,(min_le_left _ _).trans hi⟩

variable [Nonempty I]
theorem generated_on_thick (ha : B.a = -1) (hb : B.b = -1)
    (ct : Continuous q) (zero : q 0 = 0) (r : ℝ) (hr : 0 < r)
    (conn : IsConnected (Horoball.thick l r)) :
    Generated (FiniteIsometries.diagonal B d) := by
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have := isConnected_iff_connectedSpace.mp conn
  obtain ⟨a,pa,low⟩ := lower_on_thick B I d q ct zero r hr
  apply generated B I d ha hb
  refine ShortCover.finite_generation P (regular B d u (axes B I) (faithful B I))
    (fun g : Horoball.thick l r => f g.val) pa zero_lt_one ?_
    (fun g => (volume B I d hd g.val).le) low
    (fun z i => (motion_continuous B I d z i).comp continuous_subtype_val)
    (height_stable B I d q r) ?_
  · intro g he
    have hv := volume B I d hd g.val
    rw [he,abs_zero] at hv
    exact zero_ne_one hv
  intro b pb
  obtain ⟨S,fin,h⟩ := bounded B I d b pb
  exact ⟨S,fin,fun g => h g.val⟩

theorem generated_by_heights (ha : B.a = -1) (hb : B.b = -1)
    [PreconnectedSpace X] [LocallyConnectedSpace X]
    (ct : Continuous q) (zero : q 0 = 0)
    (small : ∀ b : ℝ, 0 < b → ∃ r : ℝ, 0 < r ∧ ∀ (z : N) g,
      l z g ≤ r → ∀ i, |integralMap (f g) z.val i| < b)
    (slice : ∀ r : ℝ, 0 < r → ∀ z : N, IsPreconnected {g | l z g = r})
    (order : ∀ z w : N, P z.val w.val = 0 →
      l z = l w ∨ (∀ y, l z y < l w y) ∨ ∀ y, l w y < l z y) :
    Generated (FiniteIsometries.diagonal B d) := by
  obtain ⟨b,pb,pair⟩ := short_orthogonal B I d
  obtain ⟨r,hr,h⟩ := small (min b 1) (lt_min pb zero_lt_one)
  apply generated_on_thick B I d q ha hb ct zero r hr
  apply Horoball.thick_connected l r _ _ (height_ct B I d q ct) (slice r hr)
  · intro z w g hz hw
    exact order z w (pair g _ _ (fun i => (h z g hz i).trans_le (min_le_left _ _))
      (fun i => (h w g hw i).trans_le (min_le_left _ _)))
  · intro g
    refine ((short_finite B I d g (lt_min pb zero_lt_one)).preimage
      (Subtype.val_injective (p := fun z : T → ℤ => z ≠ 0 ∧ P z z = 0)).injOn).subset ?_
    intro z hz
    exact h z g (le_of_lt hz)
  refine ⟨1,fun z => le_of_not_gt fun hz => z.property.1 (origin B I d z.val ?_)⟩
  exact fun i => (h z 1 hz.le i).trans_le (min_le_right _ _)

end
end ACSP.Arithmetic.IntegralRows
