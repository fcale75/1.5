import ACSP.HurwitzBinaryVanishing

/-! # Triviality of the degree two cohomology needed at both levels -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]
open Sp FiniteModel.Blocks Matrix groupCohomology

theorem binary_six {F : Type} [Field F] [Fintype F] (two : (2:F) ≠ 0)
    (odd : Odd (Fintype.card F))
    (planes : ∀ {E : Type} [Group E] {p : E →* GroupSp (Fin 3) F}, Extension p k →
      ∀ f : SpecialLinearGroup (Fin 2) F →* GroupSp (Fin 3) F, Lifts p f) :
    BinarySplitting (GroupSp (Fin 3) F) k := by
  intro A _ p X
  apply X.odd_index (MonoidHom.id _) enlarged (odd_index odd SymplecticCount.relative_order)
  exact normalizer_lift X two (planes X)

variable (k)

theorem three_vanishes :
    Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) (ZMod 3)) k)) := by
  apply BinarySplitting.vanishes
  exact binary_six (by decide) (by rw [ZMod.card]; decide) (fun X => X.plane_three)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem five_vanishes :
    Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) (ZMod 5)) k)) := by
  apply BinarySplitting.vanishes
  exact binary_six (by decide) (by rw [ZMod.card]; decide) (fun X => X.plane_five)

end
end ACSP.Hurwitz.Multiplier
