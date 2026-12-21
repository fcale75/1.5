import ACSP.GenericSpecialization

/-! # Exceptional ratios in the normalized principal series

At the uniformizer we exclude the values 1, t, t⁻¹ for the ratio of
each pair of inducing characters in the same linear factor. These
conditions are sufficient for the interpolation argument. -/
namespace ACSP.Picard.Sim
open LocalInertia
open scoped Classical
noncomputable section
variable {I K : Type} [Field K] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I

def ratioElement (t : ℕ) [Fact t.Prime] (i : I) (r j : Fin 3) : Torus ℚ_[t] I :=
  diagonalUnit i r (uniformizer t) / diagonalUnit i j (uniformizer t)

theorem ratio_expands (i : I) {r j : Fin 3} (ne : r ≠ j) :
    1 < ‖((ratioElement t i r j).2 i j).val‖ := by
  change 1 < ‖(((if i = i ∧ j = r then uniformizer t else 1) /
    (if i = i ∧ j = j then uniformizer t else 1))).val‖
  rw [ite_eq_right (fun e => ne e.2.symm),ite_eq_left ⟨rfl,rfl⟩,one_div,Units.val_inv_eq_inv_val,norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr (uniformizer t).ne_zero)).mpr Padic.norm_p_lt_one

def GoodRatios (η : (T) →* Kˣ) : Prop :=
  ∀ (i : I) (r j : Fin 3), r ≠ j →
    (η (ratioElement t i r j)).val ∉ ({1,(t : K),(t : K)⁻¹} : Finset K)

variable [Fintype I]

def excludedRatios (t : ℕ) [Fact t.Prime] (I : Type) [Fintype I] (q : Kˣ) :
    Finset (Torus ℚ_[t] I × K) :=
  let pairs := (Finset.univ : Finset (I × Fin 3 × Fin 3)).filter (fun e => e.2.1 ≠ e.2.2)
  (pairs ×ˢ ({1,(t : K),(t : K)⁻¹} : Finset K)).image (fun p =>
    let a := ratioElement t p.1.1 p.1.2.1 p.1.2.2
    (a,(halfModulus t I q a).val * p.2))

theorem excluded_expand (q : Kˣ) (p : (T) × K) (hp : p ∈ excludedRatios t I q) :
    ∃ i j, 1 < ‖(p.1.2 i j).val‖ := by
  obtain ⟨⟨⟨i,r,j⟩,c⟩,mem,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨i,j,ratio_expands i (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2⟩

theorem normalized_good (q : Kˣ) (χ : (T) →* Kˣ)
    (avoid : ∀ p ∈ excludedRatios t I q, (χ p.1).val ≠ p.2) :
    GoodRatios (normalized 1 (inverseHalf q) χ) := by
  intro i r j ne bad
  let a := ratioElement t i r j
  let η := normalized 1 (inverseHalf q) χ
  apply avoid (a,(halfModulus t I q a).val * (η a).val)
  · exact Finset.mem_image.mpr ⟨((i,r,j),(η a).val),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,bad⟩,rfl⟩
  change (χ a).val = ((halfModulus t I q * η) a).val
  rw [show halfModulus t I q * η = χ from normalize_cancel q χ]

end
end ACSP.Picard.Sim
