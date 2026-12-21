import ACSP.TernaryIndex

/-! # Integral lattices in a rational quadratic space -/
namespace ACSP.Ternary
open Matrix
noncomputable section

def Realizes (A : Mat ℚ) (B : Mat ℤ) : Prop :=
  ∃ P : Mat ℚ, P.det ≠ 0 ∧ Pᵀ * A * P = castMat ℚ B

variable {A : Mat ℚ} {B : Mat ℤ}

theorem cast_det (B : Mat ℤ) : (castMat ℚ B).det = (B.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det B).symm

theorem Realizes.symm (h : Realizes A B) (sym : Aᵀ = A) : Bᵀ = B := by
  obtain ⟨P,_,eq⟩ := h
  have e : (castMat ℚ B)ᵀ = castMat ℚ B := by rw [← eq]; simp [sym,Matrix.mul_assoc]
  ext i j
  exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) e)

theorem Realizes.positive (h : Realizes A B) (pos : Positive A) : Positive B := by
  obtain ⟨P,nz,eq⟩ := h
  have inj := Matrix.mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x hx
  have n : P *ᵥ (Int.castRingHom ℚ ∘ x) ≠ 0 := by
    intro bad
    have ex := inj (bad.trans (mulVec_zero P).symm)
    exact hx (funext fun i => by simpa using congrFun ex i)
  have good := pos _ n
  rw [← q_change,eq] at good
  unfold castMat at good
  rw [← q_map] at good
  exact_mod_cast (show 0 < (↑(q B x) : ℚ) from good)

theorem Realizes.det (h : Realizes A B) : ∃ d : ℚ, d ≠ 0 ∧ (B.det : ℚ) = d ^ 2 * A.det := by
  obtain ⟨P,nz,eq⟩ := h
  exact ⟨P.det,nz,by rw [← cast_det,← eq,det_mul,det_mul,det_transpose,mul_right_comm,← sq]⟩

theorem Realizes.det_pos (h : Realizes A B) (ha : 0 < A.det) : 0 < B.det := by
  obtain ⟨d,nz,eq⟩ := h.det
  have pos : 0 < (B.det : ℚ) := eq.symm ▸ mul_pos (sq_pos_of_ne_zero nz) ha
  exact_mod_cast pos

theorem Realizes.square (h : Realizes A B) (ha : IsSquare A.det) : IsSquare B.det := by
  obtain ⟨d,_,eq⟩ := h.det
  apply Rat.isSquare_intCast_iff.mp
  rw [eq,sq]
  exact IsSquare.mul ⟨d,rfl⟩ ha

theorem Realizes.change (h : Realizes A B) {U : Mat ℚ} {C : Mat ℤ}
    (nz : U.det ≠ 0) (eq : Uᵀ * castMat ℚ B * U = castMat ℚ C) : Realizes A C := by
  obtain ⟨P,n,hp⟩ := h
  refine ⟨P*U,by rw [det_mul]; exact mul_ne_zero n nz,?_⟩
  rw [← eq,← hp]
  simp [Matrix.mul_assoc]

theorem Realizes.one (h : Realizes A B) (hb : Same B 1) : Realizes A 1 := by
  obtain ⟨U,hU,e⟩ := hb
  apply h.change (U := castMat ℚ U)
  · rw [cast_det,Int.cast_ne_zero]
    intro bad
    simp [bad] at hU
  · change (Int.castRingHom ℚ).mapMatrix Uᵀ * _ * _ = _
    unfold castMat
    rw [← map_mul,← map_mul,e]

end
end ACSP.Ternary
