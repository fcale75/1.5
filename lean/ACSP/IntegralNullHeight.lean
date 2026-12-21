import ACSP.IntegralNullLine
import ACSP.IntegralRowTruncation

/-! # The norm of the negative coordinate as a height -/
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

def axisNorm (x : T → ℝ) : ℝ := norm A (C x s i)

local notation "q" => axisNorm B I s i
local notation "l" => height B I d q

omit [Fintype I] in
theorem axis_continuous : Continuous q :=
  (norm_continuous A).comp ((continuous_apply i).comp (component_ct B I s))

omit [Fintype I] in
theorem axis_zero : q 0 = 0 := by
  simp [axisNorm,RealIsometries.norm_zero]

theorem height_eq (z : N) (g : X) :
    l z g = norm A (act (g (σ s)) (B.toLocal (σ s) ∘ u z.val) i) := by
  unfold height axisNorm
  rw [motion_integer]

theorem axis_positive (hd : B.definite)
    (pos : ∀ j, j ≠ i → 0 < (D₀ j).val) (z : N) (g : X) :
    0 < l z g := by
  rw [height_eq]
  apply norm_positive A (hd _).1 (hd _).2
  apply null_axis A D₀ (hd _).1 (hd _).2 i pos
  · intro h
    have a := congrArg (act (g (σ s))⁻¹) h
    rw [← act_mul,inv_mul_cancel,act_one] at a
    have e : act (g (σ s))⁻¹ 0 = 0 := map_zero (model _ _ (g (σ s))⁻¹).val
    rw [e] at a
    apply z.property.1
    apply faithful B I
    rw [map_zero]
    funext j
    exact (B.toLocal (σ s)).injective ((congrFun a j).trans (map_zero _).symm)
  refine ((model _ _ (g (σ s))).property _ _).trans ?_
  rw [local_form]
  exact (congrArg (B.toLocal (σ s)) z.property.2).trans (map_zero _)

theorem axis_order (hd : B.definite)
    (pos : ∀ j, j ≠ i → 0 < (D₀ j).val) {e : I → D} {a : F}
    (sig : Signature (B.hermitian d) (σ s) e a)
    (z w : N) (orth : P z.val w.val = 0) :
    l z = l w ∨ (∀ y, l z y < l w y) ∨ ∀ y, l w y < l z y := by
  have nw : u w.val ≠ 0 := (map_ne_zero_iff _ (faithful B I)).mpr w.property.1
  obtain ⟨c,hc⟩ := isotropic_pair sig (x := u z.val) (y := u w.val)
    z.property.2 w.property.2 nw orth
  let t := B.toLocal (σ s)
  have eq : t ∘ u z.val = t c • (t ∘ u w.val) := by
    rw [hc]
    funext j
    exact map_mul t c (u w.val j)
  have scale (g : X) : l z g = norm A (t c) * l w g := by
    rw [height_eq,height_eq]
    change norm A ((model _ _ (g (σ s))).val (t ∘ u z.val) i) = _
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,norm_product]
    rfl
  have p := axis_positive B I d s i hd pos w
  rcases lt_trichotomy (norm A (t c)) 1 with h|h|h
  · exact Or.inr (Or.inl (fun g => (scale g).trans_lt (mul_lt_of_lt_one_left (p g) h)))
  · exact Or.inl (funext fun g => by rw [scale,h,one_mul])
  exact Or.inr (Or.inr (fun g => (lt_mul_of_one_lt_left (p g) h).trans_eq (scale g).symm))

end
end ACSP.Arithmetic.IntegralRows
