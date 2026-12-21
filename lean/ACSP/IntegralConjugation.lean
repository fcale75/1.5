import ACSP.IntegralPair

/-!
# Determinant square classes at the split place

Use coordinates in which the group fixing the integral ball is
the standard integral subgroup. Removing a scalar and diag(d,1)
from an integral matrix of determinant s²d leaves an element of
that subgroup.
-/
namespace ACSP.Sp.Line
open Matrix
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P] (O : Subring P)

theorem twist_lower (d : Pˣ) (r : P) : twist d (nOpp r) = nOpp (d.inv*r) := by
  apply Subtype.ext
  change (change d (nOpp r)).val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change,nOpp]

theorem twist_comm (c d : Pˣ) (g : SL P) : twist c (twist d g) = twist d (twist c g) := by
  apply Subtype.ext
  change (change c (change d g)).val = (change d (change c g)).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change,mul_left_comm]

theorem integral_iff [IsLocalRing O] (c : Pˣ) (g : SL P) :
    g ∈ integral O c ↔ twist c g ∈ integralMatrices O := by
  constructor
  · suffices e : integral O c ≤ (integralMatrices O).comap (twist c).toMonoidHom from
      fun h => e h
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨r,hr,rfl|rfl⟩
    · change twist c (n _) ∈ integralMatrices O
      rw [twist_n,← mul_assoc,c.val_inv,one_mul]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [n,hr]
    change twist c (nOpp _) ∈ integralMatrices O
    rw [twist_lower,← mul_assoc,c.inv_val,one_mul]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [nOpp,hr]
  intro h
  let H := (integral O c).comap (twist c⁻¹).toMonoidHom
  have up (r : P) (hr : r ∈ O) : n r ∈ H := by
    change twist c⁻¹ (n r) ∈ integral O c
    rw [twist_n]
    exact Subgroup.subset_closure ⟨r,hr,Or.inl rfl⟩
  have lo (r : P) (hr : r ∈ O) : nOpp r ∈ H := by
    change twist c⁻¹ (nOpp r) ∈ integral O c
    rw [twist_lower]
    exact Subgroup.subset_closure ⟨r,hr,Or.inr rfl⟩
  have e : change c⁻¹ (change c g) ∈ integral O c := generate_integral O H up lo h
  rwa [undo] at e

def scale (d : Pˣ) : Matrix (Fin 2) (Fin 2) P := !![d.val,0;0,1]

theorem scale_twist (d : Pˣ) (g : SL P) :
    scale d * g.val = (twist d g).val * scale d := by
  change scale d * g.val = (change d g).val * scale d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale,change,Matrix.mul_apply,Fin.sum_univ_two]
  · exact mul_comm _ _
  rw [mul_right_comm,inv_mul_cancel₀ d.ne_zero,one_mul]

theorem remove_det (d s : Pˣ) (di : d.inv ∈ O) (si : s.inv ∈ O)
    (M : Matrix (Fin 2) (Fin 2) P) (int : ∀ i j, M i j ∈ O)
    (det : M.det = s.val^2 * d.val) :
    ∃ h ∈ integralMatrices O, M = s.val • (h.val * scale d) := by
  let A := s.inv • (M * scale d⁻¹)
  have one : A.det = 1 := by
    have md : (scale d⁻¹).det = d.inv := by simp [scale,det_fin_two]
    unfold A
    rw [Matrix.det_smul,Matrix.det_mul,det,md,Fintype.card_fin]
    rw [mul_assoc (s.val^2),d.val_inv,mul_one,← mul_pow,s.inv_val,one_pow]
  refine ⟨⟨A,one⟩,?_,?_⟩
  · intro i j
    change s.inv * (M * scale d⁻¹) i j ∈ O
    have mem (a b) : scale d⁻¹ a b ∈ O := by
      fin_cases a <;> fin_cases b <;> first | exact di | exact O.zero_mem | exact O.one_mem
    rw [Matrix.mul_apply]
    exact O.mul_mem si (O.sum_mem fun j _ => O.mul_mem (int _ _) (mem _ _))
  have e : scale d⁻¹ * scale d = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scale,Matrix.mul_apply,Fin.sum_univ_two,one_apply]
  change M = s.val • (A * scale d)
  unfold A
  rw [Matrix.smul_mul,Matrix.mul_assoc,e,Matrix.mul_one,smul_smul,s.val_inv,one_smul]

end
end ACSP.Sp.Line
