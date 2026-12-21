import ACSP.OddDiagonalUnit

/-! # The diagonal image has odd order and interchanges are involutions -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix Classical
noncomputable section
variable {W G Y k R Ω : Type} [Group W] [Group G] [Group Y] [Field k]
    [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : G →* GL (Fin 2) k} {ε : Quadratic G} {j : W →* G} {w : W}

variable [CharP k 2] [TopologicalSpace G] {B : GL (Fin 2) k}


omit [TopologicalSpace G] [CharP k 2] in
theorem finite_rotations (fin : Finite ρ.range) :
    Finite (rotations (ρ.comp j) (ε.comp j)) := by
  have le : rotations (ρ.comp j) (ε.comp j) ≤ ρ.range := by
    rintro x ⟨g,rfl⟩
    exact ⟨j g.val,rfl⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

theorem Sign.odd_rotations (s : Sign (basisChange ρ B) ε)
    [Fintype (rotations (ρ.comp j) (ε.comp j))] :
    Odd (Fintype.card (rotations (ρ.comp j) (ε.comp j))) := by
  apply Nat.not_even_iff_odd.mp
  intro even
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp even)
  obtain ⟨g,hg,e⟩ := rotations.preimage (ρ.comp j) (ε.comp j) x
  have sq : ρ (j g) ^ (2^1 : ℕ) = 1 := by
    change (ρ.comp j g) ^ (2^1 : ℕ) = 1
    have E := pow_orderOf_eq_one x
    rw [hx] at E
    rw [e,pow_one,← Subgroup.coe_pow,E,Subgroup.coe_one]
  have eq := change_identity (diagonal_two_power ((s.diag (j g)).mp hg) (power_change B sq))
  have ex : x = 1 := Subtype.ext (e.symm.trans eq)
  simp [ex] at hx

theorem Sign.involution (s : Sign (basisChange ρ B) ε) (det : ∀ g, (ρ g).val.det = 1)
    {g : G} (h : ε g ≠ 1) : ρ (g*g) = 1 := by
  have a := (s.anti g).mp h
  have d := (det_change (ρ := ρ) B g).trans (det g)
  rw [det_fin_two,a.1,zero_mul,zero_sub,CharTwo.neg_eq] at d
  apply change_identity (B := B)
  rw [map_mul]
  apply Units.ext
  rw [Units.val_mul,Units.val_one]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2,d,mul_comm]

omit [TopologicalSpace G] [CharP k 2] in
theorem moved {H : AddSubgroup (Fin 2 → k)} (span : Submodule.span k (H : Set (Fin 2 → k)) = ⊤)
    (nz : ρ (j w) ≠ 1) : ∃ x ∈ H, (ρ (j w)).val *ᵥ x ≠ x := by
  by_contra! fixed
  apply nz
  apply Units.ext
  apply Matrix.mulVec_injective
  funext x
  rw [Units.val_one,Matrix.one_mulVec]
  have mem : x ∈ Submodule.span k (H : Set (Fin 2 → k)) := by rw [span]; trivial
  induction mem using Submodule.span_induction with
  | mem x h => exact fixed x h
  | zero => rw [mulVec_zero]
  | add x y _ _ ex ey => rw [mulVec_add,ex,ey]
  | smul c x _ ex => rw [mulVec_smul,ex]

end
end ACSP.TwoLines
