import ACSP.TwoLines
import ACSP.UpperDensity
import Mathlib.Topology.LocallyConstant.Basic

/-!
# From inert primes to a uniform bound in finite images

The Chebotarev hypothesis is an upper bound for conjugacy-stable
sets in finite quotients. A single lower bound from the upper density
of S works for every representation, even if both the image and the
exceptional finite set vary with the depth.
-/
namespace ACSP.Counting
open Matrix Filter TwoLines
open scoped Matrix
noncomputable section
variable {Q G : Type} [Group G] [TopologicalSpace G] {C : Counting Q}
    {S : Set Q} {frob : Q → G}

def Chebotarev (C : Counting Q) (frob : Q → G) : Prop :=
  ∀ {H : Type} [Group H] [Finite H] (p : G →* H), Function.Surjective p →
    IsLocallyConstant p → ∀ B : Set H, (∀ x y, IsConj x y → x ∈ B → y ∈ B) →
    ∀ δ : ℝ, (Nat.card B : ℝ) < δ * Nat.card H →
      ∀ᶠ n in atTop, C.count n {q | p (frob q) ∈ B} ≤ δ * C.total n

theorem Positive.uniform (pos : C.Positive S) (ch : C.Chebotarev frob) :
    ∃ d : ℕ, ∀ {H : Type} [Group H] [Finite H] (p : G →* H),
      Function.Surjective p → IsLocallyConstant p →
      ∀ B : Set H, (∀ x y, IsConj x y → x ∈ B → y ∈ B) →
      (∀ᶠ q in C.full, q ∈ S → p (frob q) ∈ B) →
      2 * Nat.card H < d * Nat.card B := by
  obtain ⟨δ,hδ,many⟩ := pos
  obtain ⟨d,hd⟩ := exists_nat_gt (2 / (δ/2))
  have ha : 2 < d * (δ/2) := (div_lt_iff₀ (half_pos hδ)).mp hd
  refine ⟨d,fun {H} _ _ p surj lc B conj inc => ?_⟩
  have bound : δ/2 * Nat.card H ≤ (Nat.card B : ℝ) := by
    by_contra! fail
    let A := {q | p (frob q) ∈ B}
    let E := {q | q ∈ S → q ∈ A}
    have small : E ∈ C.full := inc
    obtain ⟨n,big,up,exc⟩ := (many.and_eventually
      ((ch p surj lc B conj _ fail).and (small _ (half_pos hδ)))).exists
    have sub : S ⊆ A ∪ Eᶜ := by
      intro q hq
      exact or_iff_not_imp_right.mpr fun h => (not_not.mp h : q ∈ E) hq
    have le := (C.mono n sub).trans (C.union_le n A Eᶜ)
    change C.count n A ≤ _ at up
    linarith
  have card : (0:ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have step := mul_lt_mul_of_pos_right ha card
  rw [mul_assoc] at step
  exact_mod_cast step.trans_le (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg d))

end
end ACSP.Counting
