import ACSP.CurveTranslationLevels

/-! # Polynomial sections on y²+y=x³

The two terms A(x), yB(x) have poles of opposite parity. The degree
of the norm A²+AB+x³B² is their maximum pole order at infinity.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial Module
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {n : ℕ}

def normPoly (A B : k[X]) : k[X] := A^2 + X^3 * B^2 + A*B

theorem norm_degree {A B : k[X]} (hb : B ≠ 0) :
    (normPoly A B).natDegree = max (2*A.natDegree) (3+2*B.natDegree) := by
  have e : (X^3 * B^2).natDegree = 3+2*B.natDegree := by
    rw [natDegree_mul (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 2 hb),natDegree_X_pow,natDegree_pow]
  have s : (A^2 + X^3 * B^2).natDegree = max (2*A.natDegree) (3+2*B.natDegree) := by
    by_cases le : 2*A.natDegree < 3+2*B.natDegree
    · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow,e]; exact le),
        e,max_eq_right le.le]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow,e]; omega),
      natDegree_pow,max_eq_left (by omega)]
  rw [normPoly,natDegree_add_eq_left_of_natDegree_lt,s]
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

theorem norm_zero (A B : k[X]) : normPoly A B = 0 ↔ A = 0 ∧ B = 0 := by
  by_cases hb : B = 0
  · simp [hb,normPoly]
  have d := norm_degree (A := A) hb
  constructor
  · intro h
    rw [h,natDegree_zero] at d
    omega
  exact fun e => (hb e.2).elim

theorem bound (A B : k[X]) :
    (normPoly A B).natDegree ≤ n ↔
      A ∈ degreeLT k (n / 2 + 1) ∧ B ∈ degreeLT k ((n - 1) / 2) := by
  have lt (P : k[X]) (m : ℕ) : P ∈ degreeLT k m ↔ P = 0 ∨ P.natDegree < m := by
    by_cases h : P = 0
    · simp [h]
    rw [mem_degreeLT,degree_eq_natDegree h,or_iff_right h]
    exact WithBot.coe_lt_coe
  rw [lt,lt]
  by_cases hb : B = 0
  · rw [hb]
    simp only [normPoly,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,natDegree_pow]
    by_cases ha : A = 0
    · simp [ha]
    simp only [ha, false_or, true_or, and_true]
    omega
  rw [norm_degree hb,or_iff_right hb]
  by_cases ha : A = 0
  · simp only [ha,natDegree_zero,true_or,true_and]
    omega
  rw [or_iff_right ha]
  omega

abbrev Space (k : Type) [Field k] (n : ℕ) :=
  ↥(degreeLT k (n / 2 + 1)) × ↥(degreeLT k ((n-1)/2))

def coords (k : Type) [Field k] (n : ℕ) :
    Space k n ≃ₗ[k] (Fin (n/2+1) → k) × (Fin ((n-1)/2) → k) :=
  (degreeLTEquiv k _).prodCongr (degreeLTEquiv k _)

theorem finite (k : Type) [Field k] (n : ℕ) : FiniteDimensional k (Space k n) :=
  FiniteDimensional.of_injective (coords k n).toLinearMap (coords k n).injective

theorem dimension (k : Type) [Field k] (n : ℕ) (pos : 0 < n) :
    finrank k (Space k n) = n := by
  rw [(coords k n).finrank_eq,finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
  omega

def poly (z : Space k n) := normPoly z.1.val z.2.val

theorem degree_le (z : Space k n) : (poly z).natDegree ≤ n :=
  (bound _ _).mpr ⟨z.1.property,z.2.property⟩

theorem nonzero {z : Space k n} (nz : z ≠ 0) : poly z ≠ 0 := by
  intro h
  obtain ⟨a,b⟩ := (norm_zero _ _).mp h
  exact nz (Prod.ext (Subtype.ext a) (Subtype.ext b))

theorem scale_poly (z : Space k n) (c : k) :
    poly (c • z) = C c ^ 2 * poly z := by
  change normPoly (c • z.1.val) (c • z.2.val) = _
  rw [smul_eq_C_mul,smul_eq_C_mul]
  unfold poly normPoly
  ring

theorem scale_degree (z : Space k n) {c : k} (hc : c ≠ 0) :
    (poly (c • z)).natDegree = (poly z).natDegree := by
  rw [scale_poly]
  by_cases h : poly z = 0
  · rw [h,mul_zero]
  rw [natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr hc)) h,natDegree_pow,natDegree_C,mul_zero,
    zero_add]

end
end ACSP.Inversion.HamiltonCurve.Pole
