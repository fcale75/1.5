import ACSP.HurwitzFrameTail

/-! # Adjoining a pair to a frame in the orthogonal complement -/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)
variable {n : ℕ} (alt : B.IsAlt)

variable (e : Pair B) (y : Frame (B.restrict (perp B e)) n)

def prepend : Fin (n+1) → V × V :=
  Fin.cases e.val (fun i => ((y.val i).1.val,(y.val i).2.val))

include alt in
theorem reverse_zero {v w : V} (h : B v w = 0) : B w v = 0 := by
  rw [← alt.neg_eq v w,h,neg_zero]

include alt in
theorem prepend_good : Good B (prepend B e y) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [prepend,alt.self_eq_zero,e.property,← alt.neg_eq e.val.1 e.val.2]
  · rename_i j
    have h := (perp_iff B e _).mp (y.val j).1.property
    have k := (perp_iff B e _).mp (y.val j).2.property
    simp [prepend,h.1,h.2,k.1,k.2,Ne.symm (Fin.succ_ne_zero j)]
  · rename_i i
    have h := (perp_iff B e _).mp (y.val i).1.property
    have k := (perp_iff B e _).mp (y.val i).2.property
    simp [prepend,reverse_zero B alt h.1,reverse_zero B alt h.2,
      reverse_zero B alt k.1,reverse_zero B alt k.2]
  rename_i i j
  simp only [Fin.succ_inj]
  exact y.property i j

def splitFrame (n : ℕ) :
    Frame B (n+1) ≃ Σ e : Pair B, Frame (B.restrict (perp B e)) n where
  toFun x := ⟨headPair B x,tailFrame B x⟩
  invFun u := ⟨prepend B u.1 u.2,prepend_good B alt u.1 u.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  right_inv := by rintro ⟨p,f⟩; rfl

end
end ACSP.Hurwitz.SymplecticCount
