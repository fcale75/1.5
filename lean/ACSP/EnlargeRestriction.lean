import ACSP.AwayFromLevel

/-! # Enlarging a family of places while keeping the denominator fixed -/
namespace ACSP.Counting

theorem Positive.enlarge_restriction {Q : Type} {C : Counting Q} {S T : Set Q}
    {V : Set T} (le : S ⊆ T)
    (h : (C.restrict S).Positive ((fun q : S => (⟨q.val,le q.property⟩ : T)) ⁻¹' V)) :
    (C.restrict T).Positive V := by
  let X := (Subtype.val : T → Q) '' V
  have e : (Subtype.val : T → Q) ⁻¹' X = V :=
    Set.preimage_image_eq _ Subtype.val_injective
  rw [← e] at h ⊢
  change (C.restrict S).Positive (Subtype.val ⁻¹' X) at h
  obtain ⟨δ,pos,many⟩ := h
  refine ⟨δ,pos,many.mono fun n hn => ?_⟩
  rw [count_restrict] at hn ⊢
  exact lt_of_lt_of_le hn (C.mono n (Set.inter_subset_inter_right X le))

end ACSP.Counting
