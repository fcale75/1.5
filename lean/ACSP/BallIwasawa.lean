import ACSP.IntegralConjugation

/-!
# Translating a ball by an element of SL₂

Right multiplication by an integral matrix makes the lower left
entry zero. The upper triangular factor then gives an upper shear
and a dilation. The same statement holds for the integral subgroup
in the coordinates scaled by the parameter of the ball.
-/
namespace ACSP.Sp.Line
open Matrix
open scoped Matrix
noncomputable section
variable {F : Type*} [Field F] {O : Subring F}

theorem upper_by_integral (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O) (g : SL F) :
    ∃ h ∈ integralMatrices O, (g*h).val 1 0 = 0 := by
  by_cases l : g.val 1 0 = 0
  · exact ⟨1,(integralMatrices O).one_mem,by rwa [mul_one]⟩
  by_cases h : g.val 1 1 / g.val 1 0 ∈ O
  · let x := -(g.val 1 1 / g.val 1 0)
    have m : x ∈ O := O.neg_mem h
    refine ⟨n x * weyl F,(integralMatrices O).mul_mem ?_ ?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [n,m]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [weyl]
    change (g.val * ((n x).val * (weyl F).val)) 1 0 = 0
    simp [n,weyl,Matrix.mul_apply,Fin.sum_univ_two,x,mul_div_cancel₀ _ l]
  have r : g.val 1 1 ≠ 0 := by
    intro z
    exact h (by simp [z])
  have h := (val _).resolve_left h
  rw [inv_div] at h
  let x := -(g.val 1 0 / g.val 1 1)
  have m : x ∈ O := O.neg_mem h
  refine ⟨nOpp x,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nOpp,m]
  change (g.val * (nOpp x).val) 1 0 = 0
  simp [nOpp,Matrix.mul_apply,Fin.sum_univ_two,x,mul_div_cancel₀ _ r]

theorem upper_triangular {g : SL F} (zero : g.val 1 0 = 0) :
    ∃ (r : F) (d : Fˣ), g = n r * diag d := by
  have e := g.property
  rw [det_fin_two,zero,mul_zero,sub_zero] at e
  let d : Fˣ := ⟨g.val 0 0,g.val 1 1,e,(mul_comm _ _).trans e⟩
  refine ⟨g.val 0 1 * g.val 0 0,d,Subtype.ext ?_⟩
  change g.val = (n _).val * (diag d).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n,diag,d,Matrix.mul_apply,Fin.sum_univ_two,zero,mul_assoc,e]

theorem ball_iwasawa [IsLocalRing O] (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (c : Fˣ) (g : SL F) :
    ∃ (r : F) (d : Fˣ) (h : SL F), h ∈ integral O c ∧ g = n r * diag d * h := by
  obtain ⟨h,m,z⟩ := upper_by_integral val (twist c g)
  obtain ⟨r,d,e⟩ := upper_triangular z
  refine ⟨c.inv*r,d,(twist c).symm h⁻¹,?_,?_⟩
  · rw [integral_iff,MulEquiv.apply_symm_apply]
    exact (integralMatrices O).inv_mem m
  have fix : twist c (diag d) = diag d := by
    apply Subtype.ext
    change (change c (diag d)).val = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [change,diag]
  apply (twist c).injective
  rw [map_mul,map_mul,twist_n,fix,MulEquiv.apply_symm_apply,← mul_assoc,c.val_inv,
    one_mul,← e,mul_inv_cancel_right]

end
end ACSP.Sp.Line
