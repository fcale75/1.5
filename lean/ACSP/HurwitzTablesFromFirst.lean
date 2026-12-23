import ACSP.HurwitzTwistsFromFirst

/-! # Three tables from the first twist on the even functions

Only the two generators in the first twist must be compared with
the formula. In particular no second choice of basis or descent
of the Weil representation is required.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D : Formulas F k) {t : k} (root : t^2+t+1 = 0)
local notation "q₀" => Fintype.card F
local notation "d₀" => Formula.degree (Fintype.card F)

omit [N.Normal] in
theorem tables_from_first (hp : q₀ = 3 ∨ q₀ = 5)
    (a : k) (poly : a^d₀ = 1+a) (ht : t = a^(if q₀ = 3 then 1 else 5))
    {L : Type} [Field L] [Algebra BinaryMinor.F L] [Algebra L k]
    (u : Basis (Fin d₀) BinaryMinor.F L) (hu : ∀ i, algebraMap L k (u i) = a^i.val)
    {n : ℕ} (size : count q₀ = n*d₀) (hn : 0 < n) (c : Basis (Fin n) k (Y F k))
    (origin : c.coord ⟨0,hn⟩ = evaluation F k)
    (b : ℕ → Y F k) (hb : PowerBlocks a b n d₀) (hc : ∀ i, b (i.val*d₀) = c i)
    (first : ColumnIdentity (R.coefficients (evenAction C D) (character t root))
      b (count q₀) (Formula.column q₀)) : Tables R C D t root := by
  have hr : 0 < d₀ := by unfold Formula.degree; split <;> decide
  have one : u ⟨0,hr⟩ = 1 := by
    apply (algebraMap L k).injective
    rw [hu,map_one]
    exact pow_zero a
  have matchb (χ : H →* k) : Matches (R.coefficients (evenAction C D) χ) c u b := by
    intro i j
    change b (i.val + d₀*j.val) = algebraMap L k (u i) • c j
    rw [add_comm,mul_comm d₀,hb _ j.isLt _ i.isLt,hc,hu]
  have other := retwisted_columns a b R (evenAction C D) root hp poly size ht hb first
  rw [size] at first other
  have plain := other false
  have square := other true
  exact ⟨other_from_columns (R.coefficients (evenAction C D) 1) c u b (matchb 1) hr one size rfl false plain,
    first_from_columns (R.coefficients (evenAction C D) (character t root)) c u b (matchb (character t root)) hr one size rfl hn _ origin first,
    other_from_columns (R.coefficients (evenAction C D) ((character t root)^2)) c u b (matchb ((character t root)^2)) hr one size rfl true square⟩

end
end ACSP.Hurwitz.FiniteModel
