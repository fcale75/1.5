import ACSP.DepthSamples

/-! # Choosing one representative from each pair of nonzero cosets -/
namespace ACSP.Sp.Parameter.Depth
noncomputable section
variable {Y : Type} [AddCommGroup Y] (e : Y ↪ ℕ)

abbrev Half := {y : Y // e y < e (-y)}

theorem Half.nonzero (y : Half e) : y.val ≠ 0 := by
  intro h
  have a := y.property
  rw [h,neg_zero] at a
  exact lt_irrefl _ a

def signs : Half e × Bool → {y : Y // y ≠ 0}
  | (y,true) => ⟨y.val,Half.nonzero e y⟩
  | (y,false) => ⟨-y.val,neg_ne_zero.mpr (Half.nonzero e y)⟩

theorem opposed (x y : Half e) : x.val ≠ -y.val := by
  intro h
  have a := x.property
  rw [h,neg_neg] at a
  exact (not_lt_of_ge y.property.le) a

theorem signs_bijective (free : ∀ y : Y, y = -y → y = 0) :
    Function.Bijective (signs e) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,d⟩ eq
    have h := congrArg Subtype.val eq
    cases b <;> cases d <;> simp only [signs,neg_inj,Prod.mk.injEq] at h ⊢
    · exact ⟨Subtype.ext h,trivial⟩
    · exact (opposed e y x h.symm).elim
    · exact (opposed e x y h).elim
    exact ⟨Subtype.ext h,trivial⟩
  rintro ⟨y,hy⟩
  rcases lt_trichotomy (e y) (e (-y)) with a|a|a
  · exact ⟨(⟨y,a⟩,true),rfl⟩
  · exact (hy (free _ (e.injective a))).elim
  exact ⟨(⟨-y,by rw [neg_neg]; exact a⟩,false),Subtype.ext (neg_neg y)⟩

theorem half_count [Fintype Y] (free : ∀ y : Y, y = -y → y = 0) :
    Nat.card (Half e) = (Fintype.card Y - 1) / 2 := by
  classical
  have h := Nat.card_congr (Equiv.ofBijective _ (signs_bijective e free))
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := {y : Y // y ≠ 0}),Fintype.card_subtype_compl (fun x : Y => x = 0),
    Fintype.card_subtype_eq] at h
  omega

variable {k : Type} [Field k]

def extend (u : Half e → k) (y : Y) : k :=
  if h : e y < e (-y) then u ⟨y,h⟩ else
  if h : e (-y) < e (-(-y)) then u ⟨-y,h⟩ else 0

theorem extend_value (u : Half e → k) (y : Half e) : extend e u y.val = u y :=
  by simp [extend,y.property]

theorem extend_zero (u : Half e → k) : extend e u 0 = 0 := by simp [extend]

theorem extend_even (u : Half e → k) (y : Y) : extend e u (-y) = extend e u y := by
  by_cases eq : y = -y
  · exact congrArg (extend e u) eq.symm
  rcases lt_or_gt_of_ne (show e y ≠ e (-y) from fun h => eq (e.injective h)) with a|a
  · simp [extend,a,not_lt_of_ge a.le]
  simp [extend,a,not_lt_of_ge a.le]

end
end ACSP.Sp.Parameter.Depth
