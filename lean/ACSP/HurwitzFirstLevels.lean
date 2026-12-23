import ACSP.HurwitzLevelCoordinates

/-!
# The conditional first-level formulas in the finite function models

The remaining inputs include the reduction map, comparison of the
level with full Weil functions, two cocycle generation statements
and the indicated presentation calculations. At five the extension
and its generation are still required.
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


open LevelSpace Words CentralRestriction LevelCharacters groupCohomology Weil
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    [Finite G] [PerfectRing k 2] {t : k} {root : t^2+t+1 = 0}

theorem three (C : CentralQuotient (ZMod 3) G) (D E : Formulas (ZMod 3) k)
    (opp : ∀ a, D.ψ a = E.ψ (-a)) (A : Comparisons R C D E t root)
    (s₁ : finrank k (H1 (R.coefficients (simpleAction C D) (character t root))) = 0)
    (s₂ : finrank k (H1 (R.coefficients (simpleAction C E) (character t root))) = 0) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 28 ∧
      finrank k (R.piece t) = 14 ∧ finrank k (R.piece (t^2)) = 14 :=
  (data R C D E A (oppositeModels C D E opp A.left A.right)).three
    (rankThree C) (fun i => C.π (exchange (ZMod 3) i)) (exchange_product C)
    (axes C D E opp A.right) (axes C E D (reverse D E opp) A.left)
    s₁ s₂ (full C D)

theorem five (C : CentralQuotient (ZMod 5) G) (D E : Formulas (ZMod 5) k)
    (A : Comparisons R C D E t root)
    {X : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (γ : G →* X ≃ₗ[k] X) (b : ℕ → X)
    (cols : Large.Columns64 (W := R.coefficients γ (character t root)) b)
    (e : X →ₗ[k] k) (inv : ∀ g v, e (γ g v) = e v)
    (unit : e (b 0) = 1) (away : ∀ i < 252, 4 ≤ i → e (b i) = 0)
    (dim : finrank k X = 64)
    (gen : ∀ U, Stable γ U → (∃ u ∈ U, e u ≠ 0) → U = ⊤) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 128 ∧
      finrank k (R.piece t) = 64 ∧ finrank k (R.piece (t^2)) = 64 :=
  (data R C D E A (modelsFive C D E A.left A.right)).five
    (rankFive C) γ b cols e inv unit away dim gen


end
end ACSP.Hurwitz.FiniteModel
