import ACSP.WittTranslation
import ACSP.PolarizedAction

/-! # An explicit section over the space of polarized complex structures -/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I

def lineRadius (v : Line) := Real.sqrt (height v / 2)

theorem lineRadius_pos (v : Line) : 0 < lineRadius v :=
  Real.sqrt_pos.mpr (half_pos (height_pos v))

theorem lineRadius_sq (v : Line) : (lineRadius v : ℂ)^2 = (height v : ℂ)/2 := by
  rw [← Complex.ofReal_pow,lineRadius,Real.sq_sqrt (half_pos (height_pos v)).le]
  push_cast
  rfl

def moveLine (v : Line) : V →ₗ[ℂ] V :=
  (translateWitt (v.val 1) (v.val 2 + (lineRadius v : ℂ)^2)).comp (dilateWitt (lineRadius v))

theorem moveLine_pair (v : Line) (x y : V) : pair (moveLine v x) (moveLine v y) = pair x y := by
  have h := self_height v
  rw [pair,v.property.1,map_one,one_mul,mul_one] at h
  rw [moveLine,LinearMap.comp_apply,LinearMap.comp_apply,translateWitt_pair,
    dilateWitt_pair (lineRadius_pos v).ne']
  rw [map_add,map_pow,Complex.conj_ofReal,lineRadius_sq]
  linear_combination h

theorem moveLine_center (v : Line) : moveLine v center = (lineRadius v : ℂ)⁻¹ • v.val := by
  have ne := Complex.ofReal_ne_zero.mpr (lineRadius_pos v).ne'
  funext i
  fin_cases i <;> simp [moveLine,translateWitt,dilateWitt,center,v.property.1] <;> field_simp
  ring

def fromCenter (v : Line) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (moveLine v) (isometry_bijective _ (moveLine_pair v))

theorem fromCenter_apply (v : Line) (x : V) :
    operator v (fromCenter v x) = fromCenter v (operator ⟨center,center_mem⟩ x) := by
  change operator v (moveLine v x) = moveLine v _
  rw [operator_generator v _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (lineRadius_pos v).ne')),
    ← moveLine_center,moveLine_pair,moveLine_pair,operator_generator _ 1 one_ne_zero,
    one_smul,map_smul,map_sub,map_smul,moveLine_center]

theorem structures_conjugate (L M : Structures) :
    ∃ g : V ≃ₗ[ℂ] V, (∀ x y, pair (g x) (g y) = pair x y) ∧
      ∀ x, M.val (g x) = g (L.val x) := by
  obtain ⟨v,rfl⟩ := polarizedBall.surjective L
  obtain ⟨w,rfl⟩ := polarizedBall.surjective M
  refine ⟨(fromCenter v).symm.trans (fromCenter w),?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := (fromCenter v).surjective x
    obtain ⟨y,rfl⟩ := (fromCenter v).surjective y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    exact (moveLine_pair w x y).trans (moveLine_pair v x y).symm
  intro x
  obtain ⟨x,rfl⟩ := (fromCenter v).surjective x
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change operator w _ = fromCenter w ((fromCenter v).symm (operator v (fromCenter v x)))
  rw [fromCenter_apply,fromCenter_apply,LinearEquiv.symm_apply_apply]

end
end ACSP.Picard.NegativeLines

