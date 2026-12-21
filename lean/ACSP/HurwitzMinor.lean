import ACSP.BinaryMinor
import ACSP.HurwitzRank

/-! # Binary rows of the relation matrix on the twisted simple module

Number the rows by relation, then by coordinate. The first half of
the columns corresponds to A, the second half to B.
-/
namespace ACSP.Hurwitz.Words
open BinaryMinor Module groupCohomology
noncomputable section
variable {d : ℕ} (V : Rep.{0} F H) (b : Basis (Fin d) F V)

def column (j : Fin (2*d)) : Σ _ : Gen, Fin d :=
  if h : j.val < d then ⟨false, j.val, h⟩ else ⟨true, j.val - d, by omega⟩

def matchesRows (data : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ data, ∃ hr : p.1 / d < words.length, ∃ hi : p.1 % d < d,
    ∀ j : Fin (2*d),
      matrix V b ⟨⟨p.1 / d, hr⟩, ⟨p.1 % d, hi⟩⟩ (column j) = bits (2*d) p.2 j

theorem vanishing_of_rows (data : List (ℕ × ℕ)) (js : List ℕ)
    (len : data.length = d) (h : check (2*d) js (data.map Prod.snd) = true)
    (entries : matchesRows V b data)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    (matrix V b).rank = d ∧ finrank F (H1 V) = 0 := by
  have lo := rank_bound (matrix V b) column js _ h (by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hr,hi,e⟩ := entries p hp
    exact ⟨⟨⟨_,hr⟩,⟨_,hi⟩⟩,e⟩)
  rw [List.length_map,len] at lo
  have eq := rank_formula V b free
  rw [Fintype.card_fin] at eq
  omega

end
end ACSP.Hurwitz.Words
