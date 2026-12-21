import ACSP.TernaryNormalize

/-! # Adjoining one vector divided by p -/
namespace ACSP.Ternary
open Matrix
noncomputable section

variable {B : Mat ℤ} {p : ℕ}

theorem entry {R : Type} [CommRing R] (A P : Mat R) (i j : Fin 3) :
    (Pᵀ * A * P) i j = (fun k => P k i) ⬝ᵥ (A *ᵥ fun k => P k j) := by
  rw [Matrix.mul_assoc]
  rfl

theorem index_p (hp : p.Prime) (sym : Bᵀ = B) (h : Enlargeable B p) :
    ∃ (U : Mat ℚ) (C : Mat ℤ), U.det = (p:ℚ)⁻¹ ∧
      Uᵀ * castMat ℚ B * U = castMat ℚ C := by
  obtain ⟨j,x,unit,rad,dv⟩ := normalize hp sym h
  let v : Vec ℚ := (p:ℚ)⁻¹ • (Int.castRingHom ℚ ∘ x)
  let U := (1 : Mat ℚ).updateCol j v
  let A := castMat ℚ B
  let G := Uᵀ * A * U
  have pn : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have det : U.det = (p:ℚ)⁻¹ := by
    unfold U
    rw [← cramer_apply,cramer_eq_adjugate_mulVec,adjugate_one,one_mulVec]
    simp [v,unit]
  have col : (fun k => U k j) = v := by ext; simp [U]
  have rest (i : Fin 3) (ne : i ≠ j) : (fun k => U k i) = Pi.single i (1:ℚ) := by
    ext k
    simp [U,ne,Matrix.one_apply,Pi.single_apply]
  have s : Gᵀ = G := by
    have e : Aᵀ = A := cast_sym sym
    simp [G,e,Matrix.mul_assoc]
  have diag : ∃ z : ℤ, G j j = (z:ℚ) := by
    obtain ⟨z,hz⟩ := dv
    refine ⟨z,?_⟩
    unfold G
    rw [entry,col]
    change q A v = _
    unfold v A castMat
    rw [q_smul,← q_map,hz]
    simp [pn]
  have edge (i : Fin 3) (ne : i ≠ j) : ∃ z : ℤ, G i j = (z:ℚ) := by
    obtain ⟨z,hz⟩ := rad i
    refine ⟨z,?_⟩
    unfold G
    rw [entry,rest i ne,col,single_dotProduct,one_mul]
    unfold v
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    change (p:ℚ)⁻¹ * ((B.map (Int.castRingHom ℚ) *ᵥ (Int.castRingHom ℚ ∘ x)) i) = _
    rw [← (Int.castRingHom ℚ).map_mulVec,hz]
    simp [pn]
  have integral (i k : Fin 3) : ∃ z : ℤ, G i k = (z:ℚ) := by
    by_cases hi : i = j
    · subst i
      by_cases hk : k = j
      · exact hk.symm ▸ diag
      have e : G j k = G k j := congrArg (fun M => M k j) s
      rw [e]
      exact edge k hk
    by_cases hk : k = j
    · subst k
      exact edge i hi
    refine ⟨B i k,?_⟩
    unfold G
    rw [entry,rest i hi,rest k hk,single_dotProduct,one_mul,mulVec_single_one]
    rfl
  choose c hc using integral
  exact ⟨U,Matrix.of c,det,Matrix.ext hc⟩

end
end ACSP.Ternary
