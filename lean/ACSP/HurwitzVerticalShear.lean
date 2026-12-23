import ACSP.HurwitzDirectionsFive

/-! # An integral vertical translation supplies the first transvection

The upper right quaternion reduces to the matrix unit E₂₁.
In the paired order this adds the last position to the last momentum.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
open Module groupCohomology FiniteModel LevelSpace
variable {G : Type} [Group G]
open Sp

def vertical3 : Linear := checked (T 0 (i+j+k+k)) (by decide +kernel)
def vertical5 : Linear := checked (T 0 (i+i+k)) (by decide +kernel)

theorem vertical_det {x : Linear} {u : Q} (h : mat x = T 0 u) :
    deltaTwo z root (project x) = 1 := by
  have one : residueValue z (digits 1) = 1 := by
    rw [show digits 1 = (1,0,0,0) by decide +kernel]
    simp [residueValue]
  have zero : residueValue z (digits 0) = 0 := by
    rw [show digits 0 = (0,0,0,0) by decide +kernel]
    simp [residueValue]
  rw [delta_linear,Matrix.det_fin_three]
  simp [at_two_entry,h,T,one,zero]

def initialShear (F : Type) [Field F] : GroupSp (Fin 3) F :=
  upper (squareMatrix (e₃ F 2)) (square_sym _)

theorem vertical3_image :
    residue3.onLinear split3 reduce_three vertical3 = initialShear (ZMod 3) := by
  apply Subtype.ext
  decide +kernel

theorem vertical5_image :
    residue5.onLinear split5 reduce_five vertical5 = initialShear (ZMod 5) := by
  apply Subtype.ext
  decide +kernel

variable {F : Type} [Field F] [Fintype F]
    (S : Splitting F) (images : Gen → GroupSp (Fin 3) F)
    (red : ∀ w, S.six (generatorLift w) = (images w).val)
    (C : CentralQuotient F G)

include z root in
theorem in_kernel_image {x : Linear} {u : Q} (h : mat x = T 0 u) :
    S.onLinear images red x ∈ kernelImage C (S.onWords images red C) := by
  obtain ⟨w,eq⟩ := word_surjective (project x)
  refine ⟨w,MonoidHom.mem_ker.mpr ((determinant_kernel z root w).mp ?_),?_⟩
  · rw [eq,vertical_det z root h]
  rw [Splitting.onWords,MonoidHom.comp_apply,eq]
  rfl

end
end ACSP.Hurwitz.Arithmetic
