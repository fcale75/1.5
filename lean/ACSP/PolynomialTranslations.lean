import ACSP.PolynomialColumns
import ACSP.UnitaryTranslations

/-! # Rational curves in the special unitary group in the original frame -/
namespace ACSP.QuasiSplit
open Matrix
open scoped Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3)
local notation "SL" => Matrix.SpecialLinearGroup (Fin 3)
variable {E : Type} [Field E]
open Arithmetic Depth

variable [StarRing E]

theorem conjugate_unitary (A : GL (Fin 3) E) (G : Mat E) (X : SL E)
    (unit : let U := A.valᵀ * G * (starRingEnd E).mapMatrix A.val
            X.valᵀ * U * (starRingEnd E).mapMatrix X.val = U) :
    (changeSL A X).valᵀ * G * (starRingEnd E).mapMatrix (changeSL A X).val = G := by
  let s : Mat E →+* Mat E := (starRingEnd E).mapMatrix
  let C := (A⁻¹).val
  have h₁ : Cᵀ * A.valᵀ = 1 := by rw [← transpose_mul,Units.mul_inv,transpose_one]
  have h₂ : s A.val * s C = 1 := by rw [← map_mul,Units.mul_inv,map_one]
  have u := congrArg (fun x => Cᵀ * x * s C) unit
  change (A.val * X.val * C)ᵀ * G * s (A.val * X.val * C) = G
  change Cᵀ * (X.valᵀ * (A.valᵀ * G * s A.val) * s X.val) * s C =
    Cᵀ * (A.valᵀ * G * s A.val) * s C at u
  simpa only [transpose_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_assoc Cᵀ A.valᵀ,
    h₁,h₂,mul_one,one_mul] using u

variable {F : Type} [Field F] [Algebra F E] [CharZero E]
local notation "ι" => algebraMap F E

def curve (A : GL (Fin 3) E) (b : Bool) (c y z : E) (t : F) : SL E :=
  changeSL A (translate b c (ι t * y) (ι t * z))

variable (A : GL (Fin 3) E) (b : Bool) (c y z : E)

omit [CharZero E] in
theorem curve_zero : curve A b c y z (0 : F) = 1 := by
  simp [curve,translate_zero]

omit [CharZero E] in
theorem curve_one : curve A b c y z (1 : F) = changeSL A (translate b c y z) := by
  simp [curve]

theorem curve_inv (t : F) : (curve A b c y z t)⁻¹ = curve A b c y z (-t) := by
  rw [curve,← map_inv,translate_inv,curve,map_neg,neg_mul,neg_mul]

theorem curve_unitary (sc : ∀ t : F, star (algebraMap F E t) = algebraMap F E t) (G : Mat E) (eq : A.valᵀ * G * (starRingEnd E).mapMatrix A.val = witt c)
    (hc : star c = c) (hz : star z = -z) (t : F) :
    (curve A b c y z t).valᵀ * G * (starRingEnd E).mapMatrix (curve A b c y z t).val = G := by
  apply conjugate_unitary
  dsimp only
  rw [eq]
  exact unitary b hc _ (by rw [star_mul,hz,sc,neg_mul,mul_comm])

omit [CharZero E] in
theorem curve_poly (sc : ∀ t : F, star (algebraMap F E t) = algebraMap F E t) (i j : Fin 3) :
    PolynomialEntry (fun t : F => (curve A b c y z t).val i j) := by
  have p : PolynomialEntry (fun t : F => ι t * y) :=
    PolynomialEntry.scalar.mul (.fixed _)
  have q : PolynomialEntry (fun t : F => star (ι t * y)) := by
    simp only [star_mul,sc]
    exact (PolynomialEntry.fixed _).mul .scalar
  have x := (PolynomialEntry.fixed (-c)).mul q
  have h : PolynomialEntry (fun t : F => ι t * z - c * (ι t * y) * star (ι t * y) / 2) := by
    have sub (a d : E) : a - d / 2 = a + (-1) * (d * (2:E)⁻¹) := by ring
    simp only [sub]
    exact (PolynomialEntry.scalar.mul (.fixed _)).add
      ((PolynomialEntry.fixed _).mul ((((PolynomialEntry.fixed _).mul p).mul q).mul (.fixed _)))
  refine PolynomialEntry.conjugate A (fun t : F => translate b c (ι t * y) (ι t * z)) ?_ i j
  intro k l
  cases b <;> fin_cases k <;> fin_cases l <;> first
    | exact p
    | exact x
    | exact h
    | exact PolynomialEntry.fixed 0
    | exact PolynomialEntry.fixed 1

end
end ACSP.QuasiSplit
