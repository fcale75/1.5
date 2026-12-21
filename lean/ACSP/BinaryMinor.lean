import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Lower bounds on binary matrix ranks

An integer stores a vector with coordinate zero in its low bit. The
certificate gives the rows in elimination order and a pivot column
for each row. The checker performs the eliminations itself.
-/
namespace ACSP.BinaryMinor
open Module
abbrev F := ZMod 2

def bits (n a : ℕ) : Fin n → F := fun i => if a.testBit i then 1 else 0

def eliminate (j a b : ℕ) := if b.testBit j then b ^^^ a else b

def check (n : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | j :: js, a :: rest =>
    decide (j < n) && a.testBit j && check n js (rest.map (eliminate j a))
  | _, _ => false

theorem xor_bits (n a b : ℕ) : bits n (a ^^^ b) = bits n a + bits n b := by
  funext i
  simp only [bits, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem lower {n : ℕ} (P : Submodule F (Fin n → F)) (js rows : List ℕ)
    (h : check n js rows = true) (mem : ∀ a ∈ rows, bits n a ∈ P) :
    rows.length ≤ finrank F P := by
  induction js generalizing P rows with
  | nil =>
    cases rows <;> simp_all [check]
  | cons j js ih =>
    cases rows with
    | nil => simp [check] at h
    | cons a rest =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hj, ha⟩, h⟩ := h
      let ev : (Fin n → F) →ₗ[F] F := LinearMap.proj ⟨j,hj⟩
      have haP := mem a (by simp)
      have ha1 : ev (bits n a) = 1 := by
        change bits n a ⟨j,hj⟩ = 1
        simp [bits, ha]
      have lt : P ⊓ ev.ker < P := by
        refine lt_of_le_not_ge inf_le_left (fun le => ?_)
        have he : ev (bits n a) = 0 := (le haP).2
        exact one_ne_zero (ha1.symm.trans he)
      have bound := ih (P ⊓ ev.ker) _ h (by
        intro b hb
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
        have hcP := mem c (by simp [hc])
        have e : ev (bits n c) = if c.testBit j then 1 else 0 := rfl
        rw [Submodule.mem_inf,LinearMap.mem_ker]
        unfold eliminate
        split
        · rename_i hc1
          rw [xor_bits, map_add, ha1, e, ite_eq_left hc1, CharTwo.add_self_eq_zero]
          exact ⟨P.add_mem hcP haP, rfl⟩
        · rename_i hc0
          exact ⟨hcP, by rw [e,ite_eq_right hc0]⟩)
      rw [List.length_map] at bound
      rw [List.length_cons]
      exact Nat.succ_le_of_lt <| Nat.lt_of_le_of_lt bound (Submodule.finrank_lt_finrank_of_lt lt)

theorem rank_bound {n : ℕ} {I J : Type} [Finite I] [Fintype J]
    (M : Matrix I J F) (columns : Fin n → J) (js rows : List ℕ)
    (h : check n js rows = true)
    (mem : ∀ a ∈ rows, ∃ i, ∀ j, M i (columns j) = bits n a j) :
    rows.length ≤ M.rank := by
  refine le_trans ?_ (M.rank_submatrix_le id columns)
  rw [Matrix.rank_eq_finrank_span_row (M.submatrix id columns)]
  refine lower _ js rows h ?_
  intro a ha
  obtain ⟨i,hi⟩ := mem a ha
  exact Submodule.subset_span ⟨i,funext hi⟩

end ACSP.BinaryMinor
