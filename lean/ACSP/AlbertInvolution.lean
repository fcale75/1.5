import ACSP.AlbertAction

/-!
# The two involutions associated with a quaternionic idempotent

Conjugation by 2P - 1 acts on the matrix part. On the column
the same element acts by ordinary matrix multiplication.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

def symm (P : Mat D) : Mat D := P + P - 1

omit [StarRing D] in
theorem symm_sq {P : Mat D} (e : P * P = P) : symm P * symm P = 1 := by
  simp only [symm,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,e,
    Matrix.one_mul,Matrix.mul_one]
  abel

def reflect {h P : Mat D} (hp : Pᴴ * h = h * P) (e : P * P = P) : isometries h :=
  ⟨⟨symm P,symm P,symm_sq e,symm_sq e⟩,by
    have a : (symm P)ᴴ * h = h * symm P := by
      simp only [symm,conjTranspose_sub,conjTranspose_add,conjTranspose_one,Matrix.sub_mul,
        Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hp]
    change (symm P)ᴴ * h * symm P = h
    rw [a,Matrix.mul_assoc,symm_sq e,Matrix.mul_one]⟩

def shift (P : Mat D) (z : Mat D × Col D) : Mat D × Col D :=
  (P * z.1 + z.1 * P - z.1,-(P *ᵥ z.2))

theorem reflection_coordinates {h P : Mat D} (hp : Pᴴ * h = h * P)
    (e : P * P = P) (z : Mat D × Col D) :
    shift P (shift P z) + shift P (shift P z) - z = act (reflect hp e).val z := by
  apply Prod.ext
  · change P * (P * z.1 + z.1 * P - z.1) + (P * z.1 + z.1 * P - z.1) * P -
      (P * z.1 + z.1 * P - z.1) + (P * (P * z.1 + z.1 * P - z.1) +
        (P * z.1 + z.1 * P - z.1) * P - (P * z.1 + z.1 * P - z.1)) - z.1 =
          symm P * z.1 * symm P
    have l : P * (P * z.1) = P * z.1 := by rw [← Matrix.mul_assoc,e]
    have r : z.1 * P * P = z.1 * P := by rw [Matrix.mul_assoc,e]
    simp only [symm,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      l,r,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc P z.1 P]
    abel
  · change -(P *ᵥ (-(P *ᵥ z.2))) + -(P *ᵥ (-(P *ᵥ z.2))) - z.2 = symm P *ᵥ z.2
    rw [mulVec_neg,neg_neg,mulVec_mulVec,e,symm,sub_mulVec,add_mulVec,one_mulVec]

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]

namespace Coordinates
variable (C : Coordinates F D O)

theorem off_product (P A W : Mat D) :
    C.join P 0 * C.join A W + C.join A W * C.join P 0 =
      C.join (P * A + A * P) (mixed P W) := by
  ext i j
  apply C.pair.injective
  rw [C.join_pair,Matrix.add_apply,map_add,Matrix.mul_apply,Matrix.mul_apply,map_sum,map_sum]
  apply Prod.ext <;>
    simp [C.mul,C.join_pair,Matrix.mul_apply,mixed,Finset.sum_add_distrib,
      Prod.fst_sum,Prod.snd_sum]

theorem encode_sub (z w : Mat D × Col D) :
    C.encode d (z-w) = C.encode d z - C.encode d w := by
  rw [eq_sub_iff_add_eq,← C.encode_add,sub_add_cancel]

theorem encode_zero (P : Mat D) :
    C.encode d (P,0) = C.join P 0 := by
  have e : skew (d : F) (0 : Col D) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew]
  exact congrArg (C.join P) e

def peirce (p x : Mat O) := p * x + x * p - x

def symmetry (p x : Mat O) := peirce p (peirce p x) + peirce p (peirce p x) - x

omit [StarRing O] in
theorem symmetry_polynomial (p x : Mat O) :
    symmetry p x = x - (4:ℕ) • (p * x + x * p) +
      (2:ℕ) • (p * (p * x + x * p) + (p * x + x * p) * p) := by
  simp only [symmetry,peirce,Matrix.mul_sub,Matrix.sub_mul]
  abel

variable [CharZero F]
variable {P : Mat D} (hp : Pᴴ * gram (D := D) (d : F) = gram (D := D) (d : F) * P) (trP : tr B P = 1)

include hp trP in
theorem peirce_apply (z : Mat D × Col D) :
    peirce (C.encode d (P,0)) (C.encode d z) = C.encode d (shift P z) := by
  have e : shift P z = (P * z.1 + z.1 * P,tr B P • z.2 - P *ᵥ z.2) - z := by
    apply Prod.ext
    · rfl
    · change -(P *ᵥ z.2) = tr B P • z.2 - P *ᵥ z.2 - z.2
      rw [trP,one_smul]
      abel
  rw [e,C.encode_sub,peirce,C.encode_zero]
  change C.join P 0 * C.join z.1 (skew (d : F) z.2) +
    C.join z.1 (skew (d : F) z.2) * C.join P 0 - C.encode d z = _
  rw [C.off_product,mixed_eq B d.ne_zero hp]
  rfl

include hp trP in
theorem symmetry_apply (e : P * P = P) (z : Mat D × Col D) :
    symmetry (C.encode d (P,0)) (C.encode d z) = C.encode d (act (reflect hp e).val z) := by
  rw [symmetry,C.peirce_apply B hp trP,C.peirce_apply B hp trP,
    ← C.encode_add,← C.encode_sub,reflection_coordinates hp e]

include hp trP in
theorem subgroup_reflection [IsScalarTower F O O] [SMulCommClass F O O]
    {S : ScalarStar F O} (e : P * P = P) (x : space (weights d) S) :
    ((C.subgroup B d S (reflect hp e)).val x).val = symmetry (C.join P 0) x.val := by
  change C.encode d (act (reflect hp e).val (C.decode d x.val)) = _
  rw [← C.symmetry_apply B hp trP e,C.encode_decode x.property,C.encode_zero]

end Coordinates
end
end ACSP.Cayley.Double
