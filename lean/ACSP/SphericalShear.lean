import ACSP.SphericalPolynomial

/-! # The upper unipotent group and the two diagonal matrices -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil Filter
noncomputable section
variable {P k X : Type} [Field P] [Field k] [AddCommGroup X] [Module k X]
    {O : Subring P} (ρ : GL (Fin 2) P →* X ≃ₗ[k] X)

def shear (t : P) : GL (Fin 2) P :=
  ⟨!![1,t;0,1],!![1,-t;0,1],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩

theorem shear_add (s t : P) : shear (s+t) = shear s * shear t := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem shear_integral {s : P} (h : s ∈ O) : integralGL O (shear s) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    first | exact O.zero_mem | exact O.one_mem | exact h | exact O.neg_mem h

theorem dilate_shear (π : Pˣ) (t : P) :
    dilation π * shear t = shear (π.val * t) * dilation π := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear,dilation,Sp.Line.scale,Matrix.mul_apply,Fin.sum_univ_two]

def scaling (P : Type) [Field P] : Pˣ →* GL (Fin 2) P where
  toFun := dilation
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilation,Sp.Line.scale,one_apply]
  map_mul' a b := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dilation,Sp.Line.scale,Matrix.mul_apply,Fin.sum_univ_two]

theorem scaling_integral {u : Pˣ} (a : u.val ∈ O) (b : u.inv ∈ O) :
    integralGL O (scaling P u) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    first | exact O.zero_mem | exact O.one_mem | exact a | exact b

theorem swap_dilation (π : Pˣ) :
    interchange P * dilation π * interchange P =
      GeneralLinearGroup.scalar (Fin 2) π * (dilation π)⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interchange,dilation,Sp.Line.scale,Matrix.mul_apply,Fin.sum_univ_two,
      GeneralLinearGroup.coe_scalar]

theorem triangular {g : GL (Fin 2) P} {a b : Pˣ} (z : g.val 1 0 = 0)
    (e : g.val 0 0 = a.val) (d : g.val 1 1 = b.val) :
    g = shear (g.val 0 1 / b.val) * (GeneralLinearGroup.scalar (Fin 2) b *
      scaling P (a/b)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaling,shear,dilation,Sp.Line.scale,Matrix.mul_apply,Fin.sum_univ_two,
      GeneralLinearGroup.coe_scalar,e,d,z,b.ne_zero,mul_div_cancel₀]

end
end ACSP.ClassSet.Neighbor
