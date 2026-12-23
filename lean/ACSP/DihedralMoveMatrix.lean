import ACSP.DihedralColumnImage

/-! # Changing the coordinates of the local representation -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology Matrix
open scoped Matrix
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "e" => Pi.basisFun D I

variable (C : (Matrix I I D)ˣ)

def moved : G →* Matrix I I D where
  toFun g := C.val * columns B d g * C.inv
  map_one' := by rw [map_one,mul_one,C.val_inv]
  map_mul' g h := by
    rw [map_mul]
    simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ C.inv C.val,C.inv_val,mul_one]

theorem moved_apply (g : G) : moved B d C g = C.val * columns B d g * C.inv := rfl

theorem moved_image (N : Matrix I I D) :
    N ∈ Set.range (moved B d C) ↔
      C.inv * N * C.val ∈ Set.range (columns B d) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨g,?_⟩
    rw [moved_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,C.inv_val,one_mul,
      Matrix.mul_assoc,C.inv_val,mul_one]
  rintro ⟨g,hg⟩
  refine ⟨g,?_⟩
  rw [moved_apply,hg,← Matrix.mul_assoc,← Matrix.mul_assoc,C.val_inv,one_mul,
    Matrix.mul_assoc,C.val_inv,mul_one]

theorem moved_gram (T : Matrix I I D) (eq : C.valᴴ * T * C.val = weights D d)
    (N : Matrix I I D) : N ∈ Set.range (moved B d C) ↔ Nᴴ * T * N = T := by
  rw [moved_image,columns_image,← eq]
  have cancel : C.invᴴ * C.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,C.val_inv,Matrix.conjTranspose_one]
  have inj (A L : Matrix I I D) :
      C.valᴴ * A * C.val = C.valᴴ * L * C.val ↔ A = L := by
    rw [C.mul_left_inj]
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    have z := congrArg (C.invᴴ * ·) h
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,cancel,one_mul,one_mul] at z
  rw [← inj (Nᴴ * T * N) T]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc C.invᴴ C.valᴴ,
    cancel,one_mul,← Matrix.mul_assoc C.val C.inv,C.val_inv]

variable [TopologicalSpace D] [IsTopologicalRing D] [ContinuousStar D] [T2Space D]

theorem moved_closed : IsClosedEmbedding (moved B d C) := by
  let e₀ : Matrix I I D ≃ₜ Matrix I I D :=
    { toFun := fun M => C.val * M * C.inv
      invFun := fun M => C.inv * M * C.val
      left_inv := fun M => by
        dsimp only
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.inv_val,one_mul,
          Matrix.mul_assoc,C.inv_val,mul_one]
      right_inv := fun M => by
        dsimp only
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.val_inv,one_mul,
          Matrix.mul_assoc,C.val_inv,mul_one]
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  exact e₀.isClosedEmbedding.comp (columns_closed B d)

end
end ACSP.Arithmetic.LocalIsometry
