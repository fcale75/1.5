import ACSP.OmitPrime

/-!
# The diagonal of the unitary similitude group away from t

Use multiplication in the basis 1, √a of the quadratic field.
Only the multiplier uses adeles of the rational field.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Matrix Arithmetic
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]

open Shear
variable {a : F}
local notation "E" => QuadraticAlgebra F a 0

def regular (a : F) : QuadraticAlgebra F a 0 →+* Matrix (Fin 2) (Fin 2) F where
  toFun z := !![z.re, a*z.im; z.im,z.re]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]

def blockMap (a : F) : QuadraticAlgebra F a 0 →+* Block F :=
  (algebraMap F 𝔸ᶠ[F]).mapMatrix.comp (regular a)

def blocks (t : ℕ) (a : F) : GL (Fin 3) (QuadraticAlgebra F a 0) →* GL (Fin 3) (Block F) :=
  Units.map (cut (outside F t) (idempotent F t) (blockMap a).mapMatrix.toMonoidHom)

def points (t : ℕ) (a : F) : ℚˣ × GL (Fin 3) (QuadraticAlgebra F a 0) →* Space F :=
  (scalar ℚ t).prodMap (blocks t a)

variable {t : ℕ}

theorem entry (x : GL (Fin 3) E) (i j : Fin 3) (k l : Fin 2) :
    (blocks t a x).val i j k l =
      outside F t * algebraMap F 𝔸ᶠ[F] (regular a (x.val i j) k l) +
      (1 - outside F t) * (1 : Mat (Block F)) i j k l := rfl

theorem entry_other (v : Pl) (h : (t : 𝓞 F) ∉ v.asIdeal)
    (x : GL (Fin 3) E) (i j : Fin 3) (k l : Fin 2) :
    (blocks t a x).val i j k l v =
      algebraMap F (v.adicCompletion F) (regular a (x.val i j) k l) := by
  rw [entry]
  change outside F t v * algebraMap F (v.adicCompletion F) _ +
    (1 - outside F t v) * (1 : Mat (Block F)) i j k l v = _
  rw [at_other v h,one_mul,sub_self,zero_mul,add_zero]
  rfl

end
end ACSP.Picard.Sim.Away
