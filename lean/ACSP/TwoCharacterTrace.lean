import ACSP.DenseTraceCharacters

/-! # A trace of two characters determines them up to a single permutation -/
namespace ACSP.TwoLines
variable {G K : Type} [Group G] [Field K] [CharZero K]

theorem two_character_trace (a b c d : G →* Kˣ)
    (eq : ∀ g, (a g).val + (b g).val = (c g).val + (d g).val) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases h : a = c
  · refine Or.inl ⟨h,MonoidHom.ext fun g => Units.ext ?_⟩
    have e := eq g
    rw [h] at e
    exact add_left_cancel e
  obtain ⟨w,n⟩ := DFunLike.ne_iff.mp h
  have ne : (a w).val - (c w).val ≠ 0 := sub_ne_zero.mpr fun e => n (Units.ext e)
  have sw : (a w).val = (d w).val := by
    have square := eq (w*w)
    simp only [map_mul,Units.val_mul] at square
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ ne
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    linear_combination square + ((a w).val - (b w).val - (c w).val - (d w).val) * eq w
  have s : (b w).val = (c w).val := by linear_combination eq w - sw
  have ad : a = d := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    have pair := eq (w*g)
    simp only [map_mul,Units.val_mul,s,← sw] at pair
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ ne
    linear_combination pair - (c w).val * eq g
  refine Or.inr ⟨ad,MonoidHom.ext fun g => Units.ext ?_⟩
  linear_combination eq g - congrArg Units.val (DFunLike.congr_fun ad g)

end ACSP.TwoLines
