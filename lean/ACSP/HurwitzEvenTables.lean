import ACSP.HurwitzMatchedTables

/-!
# Only three tables for a single even model are needed

The untwisted table gives generation on the finite quotient and,
with inflation in degree two, exclusion on the level. The first
twist is detected by evaluation at the origin. Frobenius gives
the second model from the first, including its inflation assertion.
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


open LevelSpace Words CentralRestriction LevelCharacters groupCohomology Presentation
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D E : Formulas F k)
open Inflation

structure Tables (t : k) (root : t^2+t+1 = 0) : Prop where
  plain : OtherTable (R.coefficients (evenAction C D) 1) (Fintype.card F) false
  first : FirstTable (R.coefficients (evenAction C D) (character t root)) (Fintype.card F)
    (evaluation F k)
  square : OtherTable (R.coefficients (evenAction C D) ((character t root)^2))
    (Fintype.card F) true

variable [PerfectRing k 2] {t : k} {root : t^2+t+1 = 0}

theorem of_tables (small : Fintype.card F = 3 ∨ Fintype.card F = 5)
    (rel : Conjugate D E) (tables : Tables R C D t root)
    (inj : InjectiveTwo (simpleAction C D) R.p)
    (coords : Coordinates C D E (onLevel R k))
    (no : Subsingleton (equivariant (Rep.trivial k H k) N)) :
    Nonempty (Comparisons R C D E t root) ∧
    finrank k (H1 (R.coefficients (simpleAction C D) (character t root))) = 0 ∧
    finrank k (H1 (R.coefficients (simpleAction C E) (character t root))) = 0 := by
  have d := other_table _ small tables.plain
  have e := other_plain R C D E rel d
  have et := other_twist R C D E rel t root (other_table _ small tables.square)
  obtain ⟨dim,test⟩ := first_table _ small _ tables.first
  refine ⟨⟨⟨generated_of_plain R C D d,generated_of_plain R C E e,coords,no,
    exclude_simple R C D inj d,exclude_simple R C E (conjugate_inflation R C D E rel inj) e,
    dim,vanishes _ et⟩⟩,twisted_simple R C D t root test,?_⟩
  exact twisted_simple R C E t root (fun c hc _ => et c hc)


end
end ACSP.Hurwitz.FiniteModel
