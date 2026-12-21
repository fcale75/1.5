import ACSP.TernaryParity

/-! # Choosing a primitive vector and changing coordinates -/
namespace ACSP.Ternary
open Matrix
noncomputable section

variable {B : Mat ℤ} {p : ℕ}

theorem q_smul {R : Type} [CommRing R] (A : Mat R) (a : R) (x : Vec R) :
    q A (a • x) = a^2 * q A x := by
  unfold q
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,sq]

/-- Bézout's identity allows us to arrange that one coordinate is exactly one.
Adding a multiple of p does not affect the norm modulo p² on the radical. -/
theorem normalize (hp : p.Prime) (sym : Bᵀ = B) (h : Enlargeable B p) :
    ∃ (j : Fin 3) (t : Vec ℤ), t j = 1 ∧ Radical B p t ∧ (p:ℤ)^2 ∣ q B t := by
  obtain ⟨x,⟨j,nz⟩,rad,dv⟩ := h
  obtain ⟨a,b,eq⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr nz
  let y : Vec ℤ := Pi.single j a
  refine ⟨j,(p:ℤ) • y + b • x,?_,?_,?_⟩
  · simp [y,mul_comm (p:ℤ) a,eq]
  · intro i
    rw [mulVec_add,mulVec_smul,mulVec_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (rad i) _)
  · rw [q_add sym,q_smul,q_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul]
    refine dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right dv _)) ?_
    rw [sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _)
      (dvd_mul_of_dvd_right (dvd_dot y rad) _)) _

def castMat (R : Type) [CommRing R] (B : Mat ℤ) : Mat R := (Int.castRingHom R).mapMatrix B

theorem cast_sym {R : Type} [CommRing R] (sym : Bᵀ = B) :
    (castMat R B)ᵀ = castMat R B := by
  change castMat R Bᵀ = _
  rw [sym]

theorem q_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Mat R) (x : Vec R) :
    f (q A x) = q (f.mapMatrix A) (f ∘ x) := by
  have eq : f ∘ (A *ᵥ x) = f.mapMatrix A *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
  unfold q
  rw [f.map_dotProduct,eq]

theorem q_change {R : Type} [CommRing R] (A P : Mat R) (x : Vec R) :
    q (Pᵀ * A * P) x = q A (P *ᵥ x) := by
  unfold q
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

end
end ACSP.Ternary
