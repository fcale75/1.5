import ACSP.PELTangent

/-! # Splitting the Deligne torus over the complex numbers -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct
local notation "ι" => Complex.I
local notation "CC" => ℂ ⊗[ℝ] ℂ
local notation "QA" => QuadraticAlgebra ℂ (-1) 0

def splitQuadratic : (QA) →ₐ[ℂ] ℂ × ℂ where
  toFun z := (z.re + z.im * ι,z.re - z.im * ι)
  map_zero' := by ext <;> simp
  map_one' := by
    apply Prod.ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by apply Prod.ext <;> simp <;> ring
  map_mul' z w := by
    apply Prod.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      Prod.fst_mul,Prod.snd_mul] <;>
      linear_combination -z.im * w.im * Complex.I_sq
  commutes' r := by apply Prod.ext <;> simp

theorem splitQuadratic_bijective : Function.Bijective splitQuadratic := by
  constructor
  · intro z w h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    apply QuadraticAlgebra.ext
    · linear_combination e / 2 + f / 2
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination e / 2 - f / 2
  rintro ⟨a,b⟩
  refine ⟨⟨(a+b)/2, (a-b)/2/ι⟩,?_⟩
  change ((a+b)/2+(a-b)/2/ι*ι,(a+b)/2-(a-b)/2/ι*ι) = _
  rw [div_mul_cancel₀ _ Complex.I_ne_zero]
  congr 1 <;> ring

def splitDeligne : (CC) ≃ₐ[ℂ] ℂ × ℂ :=
  AlgEquiv.ofBijective (splitQuadratic.comp (torusCoordinates ℂ))
    (splitQuadratic_bijective.comp (torusCoordinates_bijective ℂ))

theorem splitDeligne_tmul (x z : ℂ) :
    splitDeligne (x ⊗ₜ[ℝ] z) = (x*z, x*star z) := by
  change splitQuadratic (torusCoordinates ℂ _) = _
  rw [torusCoordinates_tmul]
  change (x*z.re + x*z.im*ι,x*z.re - x*z.im*ι) = _
  apply Prod.ext
  · simp only [mul_assoc,← mul_add,Complex.re_add_im]
  change x*z.re - x*z.im*ι = _
  rw [mul_assoc,← mul_sub]
  congr 1
  apply Complex.ext <;> simp

end
end ACSP.Picard.Sim.PEL

