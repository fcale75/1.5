import ACSP.HurwitzSplitPair

/-! # The complementary space is symplectic and has codimension two -/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)
variable (e : Pair B) (alt : B.IsAlt)

include alt

theorem perp_alt : (B.restrict (perp B e)).IsAlt :=
  fun x => alt.self_eq_zero x.val

theorem perp_nd (nd : LinearMap.SeparatingLeft B) :
    LinearMap.SeparatingLeft (B.restrict (perp B e)) := by
  intro x hx
  apply Subtype.ext
  apply nd x.val
  intro y
  obtain ⟨⟨u,v⟩,rfl⟩ := (splitPair B e alt).symm.surjective y
  have xv : B x.val v.val = 0 := hx v
  have h := (perp_iff B e x.val).mp x.property
  have l : B x.val e.val.1 = 0 := (alt.neg_eq e.val.1 x.val).symm.trans (by rw [h.1,neg_zero])
  have r : B x.val e.val.2 = 0 := (alt.neg_eq e.val.2 x.val).symm.trans (by rw [h.2,neg_zero])
  change B x.val (v.val + spanPart B e u) = 0
  simp [spanPart,xv,l,r]

theorem perp_card [Finite F] {m : ℕ} (hv : Nat.card V = (Nat.card F)^2 * m) :
    Nat.card (perp B e) = m := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.card_pos (α := F)) 2)
  rw [← hv,Nat.card_congr (splitPair B e alt),Nat.card_prod,Nat.card_prod,pow_two]

end
end ACSP.Hurwitz.SymplecticCount
