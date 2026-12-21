import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-!
# Weights for a group action with finite stabilizer orbits

Fix a base point b. The weight at x is the ratio of the sizes of the
stabilizers of b and x, measured by their indices over a common subgroup.
This works even when the center gives an infinite stabilizer.
-/
namespace ACSP.ClassSet
open MulAction Subgroup
noncomputable section
variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

def count (x y : X) : ℚ := (stabilizer G y).relIndex (stabilizer G x)

def weight (b x : X) : ℚ := count G b x / count G x b

def FiniteSuborbits (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ x y : X, (orbit (stabilizer G x) y).Finite

theorem count_orbit (x y : X) : count G x y = Nat.card (orbit (stabilizer G x) y) := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer (stabilizer G x) y)]
  rfl

theorem count_smul (g : G) (x y : X) : count G (g • x) (g • y) = count G x y := by
  unfold count
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
    relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]

variable {G}
namespace FiniteSuborbits

theorem index_ne (h : FiniteSuborbits G X) (x y : X) :
    (stabilizer G x).relIndex (stabilizer G y) ≠ 0 := by
  have : Finite (orbit (stabilizer G y) x) := (h y x).to_subtype
  have : Nonempty (orbit (stabilizer G y) x) := ⟨⟨x,mem_orbit_self _⟩⟩
  change Nat.card (↥(stabilizer G y) ⧸ stabilizer (stabilizer G y) x) ≠ 0
  rw [← Nat.card_congr (orbitEquivQuotientStabilizer (stabilizer G y) x)]
  exact Nat.card_pos.ne'

theorem positive (h : FiniteSuborbits G X) (x y : X) : 0 < count G x y :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (h.index_ne y x))

theorem weight_pos (h : FiniteSuborbits G X) (b x : X) : 0 < weight G b x :=
  div_pos (h.positive b x) (h.positive x b)

theorem common (h : FiniteSuborbits G X) (b x : X)
    {D : Subgroup G} (db : D ≤ stabilizer G b) (dx : D ≤ stabilizer G x) :
    weight G b x * (D.relIndex (stabilizer G x) : ℚ) = D.relIndex (stabilizer G b) := by
  have a := relIndex_mul_relIndex _ _ _ (le_inf db dx) inf_le_right
  have c := relIndex_mul_relIndex _ _ _ (le_inf db dx) inf_le_left
  rw [inf_relIndex_right] at a
  rw [inf_relIndex_left] at c
  rw [weight, ← a, ← c, Nat.cast_mul, Nat.cast_mul]
  change count G b x / count G x b * (_ * count G x b) = _ * count G b x
  rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (h.positive x b).ne', mul_comm]

theorem balance (h : FiniteSuborbits G X) (b x y : X) :
    weight G b x * count G x y = weight G b y * count G y x := by
  let H := stabilizer G x ⊓ stabilizer G y
  let D := stabilizer G b ⊓ H
  have n : D.relIndex H ≠ 0 := by
    rw [show D = stabilizer G b ⊓ H from rfl, inf_relIndex_right]
    exact mt (relIndex_eq_zero_of_le_right (show H ≤ stabilizer G x from inf_le_left))
      (h.index_ne b x)
  have eq := (h.common b x (D := D) inf_le_left (inf_le_right.trans inf_le_left)).trans
    (h.common b y (D := D) inf_le_left (inf_le_right.trans inf_le_right)).symm
  rw [← relIndex_mul_relIndex D H _ inf_le_right inf_le_left,
    ← relIndex_mul_relIndex D H _ inf_le_right inf_le_right, Nat.cast_mul, Nat.cast_mul,
    ← mul_assoc, ← mul_assoc, mul_right_comm, mul_right_comm (weight G b y)] at eq
  have e := mul_right_cancel₀ (Nat.cast_ne_zero.mpr n : (D.relIndex H : ℚ) ≠ 0) eq
  unfold H at e
  rwa [inf_relIndex_left, inf_relIndex_right] at e

theorem invariant_of_square (h : FiniteSuborbits G X) (b x : X) (g : G)
    (hg : ∀ k : G, Commute (g*g) k) : weight G b (g • x) = weight G b x := by
  have hs : stabilizer G (g • g • x) = stabilizer G x := by
    ext k
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← mul_smul g g, ← mul_smul,
      ← (hg k).eq, mul_smul (g*g) k]
    exact (MulAction.injective (g*g)).eq_iff
  have e : count G (g • x) x = count G x (g • x) := by
    rw [← count_smul G g x (g • x)]
    unfold count
    rw [hs]
  have eq := h.balance b (g • x) x
  rw [e] at eq
  exact mul_right_cancel₀ (h.positive _ _).ne' eq

theorem invariant (h : FiniteSuborbits G X) (b x : X) (g : G)
    (fact : ∃ p : G, (∀ k, Commute (p*p) k) ∧ (∀ k, Commute ((p*g)*(p*g)) k)) :
    weight G b (g • x) = weight G b x := by
  obtain ⟨p,hp,hpg⟩ := fact
  rw [← h.invariant_of_square b (g • x) p hp, ← mul_smul, h.invariant_of_square b x _ hpg]

end FiniteSuborbits
end
end ACSP.ClassSet
