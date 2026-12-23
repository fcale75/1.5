import ACSP.HurwitzFullAction

/-! # The simple rows give a lower bound on the full matrix

Insert a zero coefficient at the origin in both the input and the
output indices. These rows and columns of the full matrix have the
same entries as the selected rows for the simple module.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module
noncomputable section
variable {n d r : ℕ} {V : Rep.{0} F H} (b : Basis (Fin n) F V)

def awayColumn (sz : d+r = n) (j : Fin (2*d)) : Σ _ : Gen, Fin n :=
  ⟨(column j).1, (column j).2.val+r, by have := (column j).2.isLt; omega⟩

theorem away_input (sz : d+r = n) (j : Fin (2*d)) :
    awayBits b r ∘ input d j.val =
      Pi.single (awayColumn sz j).1 (b (awayColumn sz j).2) := by
  have z : awayBits b r 0 = 0 := by
    rw [awayBits,Nat.zero_shiftLeft]
    exact linear_zero V _ (read_add b)
  funext g
  by_cases h : j.val < d
  · have e := away_power b r j.val (by omega)
    cases g <;> simp [awayColumn,column,input,h,z,e]
  have e := away_power b r (j.val-d) (by omega)
  cases g <;> simp [awayColumn,column,input,h,z,e]

theorem full_minor (sz : d+r = n) (m : Data) (a : Action V m (awayBits b r))
    (rows : List (ℕ × ℕ)) (js : List ℕ)
    (len : rows.length = d) (ind : check (2*d) js (rows.map Prod.snd) = true)
    (test : testRows m d rows = true) : d ≤ (matrix V b).rank := by
  rw [testRows,Bool.and_eq_true] at test
  have lo := rank_bound (matrix V b) (awayColumn sz) js _ ind (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have ht := List.all_eq_true.mp test.1 p hp
    rw [decide_eq_true_eq] at ht
    have hi : p.1 % d + r < n := by omega
    let u : Row := ⟨p.1 / d,ht.1⟩
    refine ⟨⟨u,⟨p.1 % d + r,hi⟩⟩,?_⟩
    intro j
    have e := List.all_eq_true.mp (List.all_eq_true.mp test.2 j.val (List.mem_range.mpr j.isLt)) p hp
    rw [beq_iff_eq] at e
    have t := run_word V _ _ a (input d j.val) u
    rw [away_input b sz] at t
    rw [matrix_entry]
    change b.repr (stack V _ u) _ = _
    rw [← t,away_index]
    simp only [bits,u,e])
  rwa [List.length_map,len] at lo

theorem full_lower (p : ℕ) (hp : p = 3 ∨ p = 5) (size : count p = n)
    (h : Action V (data p) (readBits b)) : width p ≤ (matrix V b).rank := by
  have a := away_action b p hp size h
  rcases hp with rfl|rfl
  · exact full_minor b (d := 26) (r := 2) size _ a rowsThree pivotsThree
      (by decide +kernel) independentThree rows_three
  exact full_minor b (d := 248) (r := 4) size _ a rowsFive pivotsFive
    (by decide +kernel) independentFive rows_five

end
end ACSP.Hurwitz.Machine
