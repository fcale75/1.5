import ACSP.HurwitzPlaneGeneration

/-! # A single factor acts by the corresponding shear and Fourier transform -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

def unitAt (i : Fin 3) : L →* (Fin 3 → L) :=
  MonoidHom.mulSingle (fun _ => L) i

def axis (i : Fin 3) : L →* J₃ := embed.comp (unitAt i)

theorem block_axis (i : Fin 3) (x : L) (r s : Fin 2) :
    block (unitAt i x) r s =
      (if r = s then (1 : M₃) else 0) +
      single i i (x.val r s - (1 : Matrix (Fin 2) (Fin 2) F) r s) := by
  change Matrix.diagonal (fun j => ((Pi.mulSingle i x : Fin 3 → L) j).val r s) = _
  ext j l
  by_cases hj : j = i
  · subst j
    by_cases hl : l = i <;> by_cases hr : r = s <;>
      simp [Matrix.one_apply,hl,hr,
        eq_comm (a := i) (b := l)]
  by_cases hr : r = s <;>
    simp [Matrix.diagonal_apply,Matrix.one_apply,hj,hr,
      Ne.symm hj]

theorem axis_n (i : Fin 3) (t : F) :
    axis i (n t) = upper (single i i (2*t)) (transpose_single _ _ _) := by
  apply Subtype.ext
  change full (unitAt i (n t)) = fromBlocks 1 (single i i (2*t)) 0 1
  simp [full,block_axis,n_val]

theorem axis_w (i : Fin 3) : axis i (w F) = exchange F i := by
  apply Subtype.ext
  change full (unitAt i (w F)) = _
  rw [exchange_matrix]
  simp only [full,block_axis]
  simp [w,← single_neg,sub_eq_add_neg]

end
end ACSP.Hurwitz.FiniteModel.Blocks
