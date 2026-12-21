import ACSP.ProjectiveTrace

/-! # The traceless centralizer of a nonscalar two by two matrix -/
namespace ACSP.Adjoint
open Matrix
noncomputable section
variable {k : Type} [Field k] [CharZero k]
local notation "M" => Matrix (Fin 2) (Fin 2) k
local notation "L" => GL (Fin 2) k

def part (X : M) : M := X - (X.trace / 2) • (1 : M)

theorem trace_part (X : M) : (part X).trace = 0 := by
  rw [part,trace_sub,trace_smul,trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
  field_simp
  ring

omit [CharZero k] in
theorem part_comm {X Y : M} (h : X*Y = Y*X) : part X * Y = Y * part X := by
  rw [part,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,h]

theorem line_of_commuting {X Y : M} (nz : X ≠ 0) (tr : X.trace = 0) (ty : Y.trace = 0)
    (h : X*Y = Y*X) : ∃ c : k, c • X = Y := by
  rw [trace_fin_two] at tr ty
  have a := congrArg (fun A : M => A 0 0) h
  have b := congrArg (fun A : M => A 0 1) h
  have c := congrArg (fun A : M => A 1 0) h
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at a b c
  have h₁ : X 0 1 * Y 1 0 = X 1 0 * Y 0 1 := by linear_combination a
  have h₂ : X 0 0 * Y 0 1 = X 0 1 * Y 0 0 := by
    linear_combination (b + Y 0 1 * tr - X 0 1 * ty) / 2
  have h₃ : X 0 0 * Y 1 0 = X 1 0 * Y 0 0 := by
    linear_combination (-c + Y 1 0 * tr - X 1 0 * ty) / 2
  have diag : X 1 1 = -X 0 0 := by linear_combination tr
  have diag' : Y 1 1 = -Y 0 0 := by linear_combination ty
  by_cases u : X 0 0 ≠ 0
  · refine ⟨Y 0 0 / X 0 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.smul_apply,
      smul_eq_mul,diag,diag'] <;> field_simp <;> grind
  by_cases v : X 0 1 ≠ 0
  · refine ⟨Y 0 1 / X 0 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.smul_apply,
      smul_eq_mul,diag,diag'] <;> field_simp <;> grind
  have w : X 1 0 ≠ 0 := by
    intro z
    apply nz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,not_ne_iff.mp u,not_ne_iff.mp v,z]
  refine ⟨Y 1 0 / X 1 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.smul_apply,
    smul_eq_mul,diag,diag'] <;> field_simp <;> grind

end
end ACSP.Adjoint
