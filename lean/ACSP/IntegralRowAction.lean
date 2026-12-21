import ACSP.IntegralRowReal

/-! # Moving the lattice by the real isometry group -/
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
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "X" => RealIsometries.full B d
local notation "C" => changeBasis B I
local notation "P" => pairing B d u
open scoped Classical

open LocalIsometry

def operate (g : X) : V →ₗ[ℝ] V where
  toFun x s := act (g (σ s)) (x s)
  map_add' x y := funext fun s => map_add (model _ _ (g (σ s))).val (x s) (y s)
  map_smul' r x := by
    funext s
    change (model _ _ (g (σ s))).val (r • x s) = r • (model _ _ (g (σ s))).val (x s)
    exact map_smul ((model _ _ (g (σ s))).val.restrictScalars ℝ) r (x s)

def motion (g : X) : (T → ℝ) →ₗ[ℝ] (T → ℝ) :=
  (C).symm.toLinearMap.comp ((operate B I d g).comp (C).toLinearMap)

omit [DecidableEq I] in
theorem motion_apply (g : X) (z : T → ℝ) (s : J) :
    C (motion B I d g z) s = act (g (σ s)) (C z s) :=
  congrFun ((C).apply_symm_apply _) s

omit [DecidableEq I] in
theorem motion_integer (g : X) (z : T → ℤ) (s : J) :
    C (integralMap (motion B I d g) z) s = act (g (σ s)) (B.toLocal (σ s) ∘ u z) := by
  change C (motion B I d g (fun j => (z j : ℝ))) s = _
  rw [motion_apply,change_integer]

theorem motion_continuous (z : T → ℤ) (i : T) :
    Continuous (fun g : X => integralMap (motion B I d g) z i) := by
  let v := C (fun j => (z j : ℝ))
  have a (s : J) : Continuous (fun g : X => act (g (σ s)) (v s)) := by
    have e : Continuous (fun g : X => g (σ s)) := continuous_apply _
    exact (LocalIsometry.action (B.localModel (σ s)) (localDiagonal d (σ s))).comp
      (e.prodMk (continuous_const (y := v s)))
  have c : Continuous (fun g : X => fun s : J =>
      (B.localModel (σ s)).vector.symm ((act (g (σ s)) (v s)) i.1) i.2.1) := by
    apply continuous_pi
    intro s
    exact (continuous_apply i.2.1).comp
      ((RealIsometries.chart B (σ s)).continuous.comp
       ((continuous_apply i.1).comp (a s)))
  exact (continuous_apply i.2.2).comp ((transform F).symm.toContinuousLinearEquiv.continuous.comp c)

theorem stable (k : ShortCover.isometries P) (g : X) :
    ∃ h : X, ∀ z, integralMap (motion B I d h) (k.val z) = integralMap (motion B I d g) z := by
  choose t ht using axes B I
  let q := lift B d u t ht k
  let a := RealIsometries.diagonal B d q
  refine ⟨g*a⁻¹,fun z => ?_⟩
  apply (C).injective
  funext s
  have eq : act (a (σ s)) (B.toLocal (σ s) ∘ u z) = B.toLocal (σ s) ∘ u (k.val z) := by
    change (B.localGroup d (σ s) q).val _ = _
    rw [localGroup,extendGroup_point]
    exact congrArg (fun v => B.toLocal (σ s) ∘ v) (lift_apply B d u t ht k z)
  rw [motion_integer,motion_integer,← eq,← act_mul]
  change act (((g*a⁻¹)*a) (σ s)) _ = _
  rw [inv_mul_cancel_right]

end
end ACSP.Arithmetic.IntegralRows
