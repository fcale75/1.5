import ACSP.InertDensity
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Even

/-!
# Independent quadratic parameters with a prescribed local condition

The type I can be restricted to quaternions satisfying the prescribed
conditions at the place over two. At each step choose a new place away
from the supports of all previous parameters. Requiring odd valuation
there makes the enlarged family independent modulo squares.
-/
namespace ACSP.Quadratic
open Filter
noncomputable section
variable {I R F : Type*} [Field F]

def Independent (a : I → Fˣ) (L : Finset I) : Prop :=
  ∀ M ⊆ L, M.Nonempty → ¬IsSquare (∏ i ∈ M, a i)

theorem independent [Infinite R] (a : I → Fˣ) (v : R → Fˣ →* Multiplicative ℤ)
    (finite : ∀ i, ∀ᶠ r in cofinite, v r (a i) = 1)
    (choose : ∀ᶠ r in cofinite, ∃ i, ¬Even (v r (a i)).toAdd)
    (d : ℕ) : ∃ L : Finset I, L.card = d ∧ Independent a L := by
  classical
  induction d with
  | zero =>
    refine ⟨∅, rfl, ?_⟩
    intro M h hM
    exact (hM.ne_empty (Finset.subset_empty.mp h)).elim
  | succ d ih =>
    obtain ⟨L,hL,ind⟩ := ih
    have outside : ∀ᶠ r in cofinite, ∀ i ∈ L, v r (a i) = 1 :=
      (eventually_all_finset L).mpr fun i _ => finite i
    obtain ⟨r,old,i,odd⟩ := (outside.and choose).exists
    have fresh : i ∉ L := by
      intro hi
      apply odd
      rw [old i hi]
      exact ⟨0, (zero_add (0:ℤ)).symm⟩
    refine ⟨insert i L,by rw [Finset.card_insert_of_notMem fresh,hL],?_⟩
    intro M sub ne sq
    by_cases hi : i ∈ M
    · have e : v r (∏ j ∈ M, a j) = v r (a i) := by
        rw [map_prod]
        apply Finset.prod_eq_single_of_mem i hi
        intro j hj diff
        exact old j ((Finset.mem_insert.mp (sub hj)).resolve_left diff)
      obtain ⟨x,hx⟩ := sq
      rw [hx,map_mul] at e
      apply odd
      rw [← e]
      exact ⟨_,rfl⟩
    · exact ind M (fun j hj => (Finset.mem_insert.mp (sub hj)).resolve_left
        (fun eq => hi (eq ▸ hj))) ne sq

variable {J : Type*} {C : Counting J} {S : Set J}

/-- Chebotarev is only applied to independent families. The final
finite set of bad primes may depend on the chosen parameter. -/
theorem select [Infinite R] (h : C.Positive S)
    (a : I → Fˣ) (v : R → Fˣ →* Multiplicative ℤ)
    (finite : ∀ i, ∀ᶠ r in cofinite, v r (a i) = 1)
    (choose : ∀ᶠ r in cofinite, ∃ i, ¬Even (v r (a i)).toAdd)
    (inert good : I → Set J) (cof : ∀ i, (good i)ᶜ.Finite)
    (chebotarev : ∀ L : Finset I, Independent a L → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      C.count n {j | ∀ i ∈ L, j ∉ inert i} ≤ ((1/2 : ℝ)^L.card + η) * C.total n) :
    ∃ i, C.Positive (S ∩ inert i ∩ good i) := by
  suffices ∃ i, C.Positive (S ∩ inert i) by
    obtain ⟨i,hi⟩ := this
    exact ⟨i,hi.cofinite (cof i)⟩
  apply h.inert
  intro d
  obtain ⟨L,eq,ind⟩ := independent a v finite choose d
  exact ⟨L,eq ▸ chebotarev L ind⟩

end
end ACSP.Quadratic
