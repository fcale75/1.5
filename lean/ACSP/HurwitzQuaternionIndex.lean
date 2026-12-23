import ACSP.HurwitzQuaternionLift

/-! # A quaternion subgroup of odd index suffices -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

namespace Extension
variable {p : E →* G} (X : Extension p k)

theorem quaternion_injective (i j : L) (e : i*i = j*j) (h : i*j*(i*j) = j*j)
    (nontriv : i*i ≠ 1) : Function.Injective (quaternionMap i j e h) := by
  have small : ∀ x : QuaternionGroup 2, x = 1 ∨ x = .a 2 ∨ x*x = .a 2 := by
    decide +kernel
  let u := quaternionMap i j e h
  have nz : u (.a 2) ≠ 1 := by
    change i^2 ≠ 1
    rwa [sq]
  apply (injective_iff_map_eq_one u).mpr
  intro x hx
  rcases small x with s|s|s
  · exact s
  · exact (nz (s ▸ hx)).elim
  exact (nz (by rw [← s,map_mul,hx,one_mul])).elim

include X in
theorem quaternion_index [Finite L] (f : L →* G)
    (size : ∃ m : ℕ, Odd m ∧ Nat.card L = m * 8)
    (i j t : L) (nontriv : i*i ≠ 1)
    (sq₁ : i*i = j*j) (sq₂ : i*j*(i*j) = j*j)
    (c : Commute (i*i) t)
    (first : t*t*i = j*(t*t)) (second : t*t*j = i*j*(t*t)) :
    Lifts p f := by
  let u := quaternionMap i j sq₁ sq₂
  have inj := quaternion_injective i j sq₁ sq₂ nontriv
  apply X.odd_image f u inj _ (X.quaternion_lift f i j t sq₁ sq₂ c first second)
  obtain ⟨m,hm,eq⟩ := size
  let a := MulEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ e => inj (congrArg Subtype.val e),u.rangeRestrict_surjective⟩
  have card : Nat.card u.range = 8 := by
    rw [← Nat.card_congr a.toEquiv,Nat.card_eq_fintype_card,QuaternionGroup.card]
  have step := u.range.index_mul_card
  rw [card,eq] at step
  exact (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) step).symm ▸ hm

end Extension
end
end ACSP.Hurwitz.Multiplier
