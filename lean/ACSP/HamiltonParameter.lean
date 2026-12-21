import ACSP.QuaternionScalarProjection
import ACSP.FiniteQuaternionNorm

/-! # Presenting Hamilton's algebra with parameters minus three and minus two -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open scoped Quaternion
variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
theorem same_division {A C : Type} [Ring A] [Ring C] [Algebra L A] [Algebra L C]
    (e : A ≃ₐ[L] C) : NoZeroDivisors A ↔ NoZeroDivisors C :=
  ⟨fun _ => e.symm.injective.noZeroDivisors e.symm (map_zero _) (map_mul _),
    fun _ => e.injective.noZeroDivisors e (map_zero _) (map_mul _)⟩

theorem hamilton_change (L : Type) [Field L] [CharZero L] :
    Nonempty (ℍ[L,-3,-2] ≃ₐ[L] ℍ[L,-1,-1]) := by
  let i : ℍ[L,-1,-1] := ⟨0,1,1,1⟩
  let j : ℍ[L,-1,-1] := ⟨0,1,-1,0⟩
  apply presentation (i := i) (j := j) (by norm_num) (by norm_num)
    (QuaternionAlgebra.finrank_eq_four _ _ _)
  · change i*i = (⟨-3,0,0,0⟩ : ℍ[L,-1,-1])
    ext <;> norm_num [i]
  · change j*j = (⟨-2,0,0,0⟩ : ℍ[L,-1,-1])
    ext <;> norm_num [j]
  · ext <;> norm_num [i,j]

def EisensteinNorm (t : L) := ∃ x y : L, x^2 + 3*y^2 = t

theorem split_iff (d : L) :
    ¬ NoZeroDivisors ℍ[L,-3,-d] ↔ EisensteinNorm (-d) := by
  constructor
  · intro h
    obtain ⟨x,y,e⟩ := (Arithmetic.BinarySplit.norm_or_division (standard (-3:L) (-d))
      (show (-3:L) ≠ 0 by norm_num)).resolve_right h
    change x^2 - -3*y^2 = -d at e
    exact ⟨x,y,by linear_combination e⟩
  rintro ⟨x,y,h⟩ div
  let q : ℍ[L,-3,-d] := ⟨x,y,1,0⟩
  have z : q * star q = 0 := by
    ext <;> simp [q]
    · linear_combination h
    all_goals ring
  have eq := (eq_zero_or_eq_zero_of_mul_eq_zero z).elim id (fun s => star_eq_zero.mp s)
  exact (one_ne_zero : (1:L) ≠ 0) (congrArg QuaternionAlgebra.imJ eq)

omit [CharZero L] in
theorem EisensteinNorm.ratio {d e : L} (hd : EisensteinNorm (-d)) (he : EisensteinNorm (-e))
    (nd : d ≠ 0) : EisensteinNorm (e/d) := by
  obtain ⟨x,y,h⟩ := hd
  obtain ⟨u,w,g⟩ := he
  refine ⟨(x*u+3*y*w)/d,(x*w-y*u)/d,?_⟩
  field_simp
  linear_combination (u^2+3*w^2)*h - d*g

end
end ACSP.LocalQuaternion

