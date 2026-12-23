import ACSP.IsogenyDegreeTower

/-! # The generic fibre of a proper map between integral schemes of the same dimension -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory Order
noncomputable section
open scoped ENat

theorem height_le_proper {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (x : X) :
    height (f x) ≤ height x := by
  have down (a : X) (b : Y) (lt : b < f a) : ∃ c : X, c < a ∧ f c = b := by
    obtain ⟨c,hc,ec⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp lt.le)
    refine ⟨c,lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hc) ?_,ec⟩
    intro ge
    apply lt.not_ge
    rw [← ec]
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp ge).map f.continuous)
  let g : Xᵒᵈ → Yᵒᵈ := fun a => OrderDual.toDual (f a.ofDual)
  suffices ∀ a : Xᵒᵈ, coheight (g a) ≤ coheight a from this (OrderDual.toDual x)
  intro a
  refine coheight_le_iff'.mpr fun p hp => ?_
  induction p using RelSeries.inductionOn generalizing a with
  | singleton => simp
  | cons p y hy ih =>
    simp only [RelSeries.head_cons] at hp
    have h : g a < p.head := by rw [← hp]; exact hy
    obtain ⟨b,hb,e⟩ := down a.ofDual p.head.ofDual h
    have lt : a < OrderDual.toDual b := hb
    grw [RelSeries.cons_length,Nat.cast_add,Nat.cast_one,ih (OrderDual.toDual b) (congrArg OrderDual.toDual e.symm)]
    exact coheight_add_one_le lt

variable {k : Type} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]

theorem generic_preimage (f : X ⟶ X) : (f.left ⁻¹' {(⊤ : X.left)}).Finite := by
  have := proper_map f
  have eq : height (⊤ : X.left) = numericalDimension X := by
    apply WithBot.coe_injective
    rw [height_top_eq_krullDim,dimension_eq X]
    rfl
  apply (Set.finite_singleton (⊤ : X.left)).subset
  intro x hx
  change f.left x = ⊤ at hx
  change x = ⊤
  have h := height_le_proper f.left x
  rw [hx] at h
  by_contra ne
  have lt : x < ⊤ := lt_of_le_not_ge le_top (fun le =>
    ne ((Scheme.le_iff_specializes.mp le).antisymm (Scheme.le_iff_specializes.mp le_top)).eq)
  apply (height_strictMono lt ?_).not_ge h
  exact lt_of_le_of_lt (height_mono (show x ≤ ⊤ from le_top)) (by rw [eq]; exact ENat.natCast_lt_top _)

end
end ACSP.FiniteDegree
