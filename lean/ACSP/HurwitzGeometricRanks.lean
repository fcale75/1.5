import ACSP.HurwitzExtendedOrigin

/-! # The small ranks over the algebraic closure

The extension field can be arbitrary. The only compatibility check
is on the two generator matrices in the chosen bases.
-/
namespace ACSP.Hurwitz.Extension
open Words Presentation Module groupCohomology
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V : Rep.{0} k H} {W : Rep.{0} K H} {n : ℕ}
    (b : Basis (Fin n) k V) (c : Basis (Fin n) K W)

open Machine BinaryMinor BaseField
variable [Algebra F k] [Module F V] [IsScalarTower F k V]
    {r : ℕ} (u : Basis (Fin r) F k)

theorem even_extension (hn : 0 < n) (p : ℕ) (hp : p = 3 ∨ p = 5)
    (size : count p = n*r) (deg : Formula.degree p = r)
    (formula : FullFormula (expanded u b) p) (h : Compatible b c) :
    (matrix W c).rank = n-1 ∧
    finrank K ((stack W).prod (originPair W (c.coord ⟨0,hn⟩))).range = n+1 ∧
    finrank K (H1 W) = 1 ∧
    (differenceAtZero W (c.coord ⟨0,hn⟩)).ker = (cob W).range := by
  have hr : r ≤ n*r := Nat.le_mul_of_pos_left r hn
  have a := full_action (expanded u b) p hp size formula
  obtain ⟨s,d⟩ := origin_checks p hp
  rw [size,deg] at s
  rw [deg] at d
  exact Extension.even b c _ h (full_free (expanded u b) p hp size a)
    (coefficient_same u b hn hr _ a s) (coefficient_diag u b hn hr _ a d)
    (coefficient_lift u b hn hr p hp deg a) (BaseField.even u b hn p hp size deg formula).1

theorem simple_extension (p : ℕ) (hp : p = 3 ∨ p = 5)
    (size : width p = n*r) (deg : Formula.degree p = r)
    (formula : SimpleFormula (expanded u b) p) (h : Compatible b c) :
    (matrix W c).rank = n ∧ finrank K (H1 W) = 0 := by
  have f (d : ℕ) (v : Basis (Fin d) F (binary V)) (sz : width p = d)
      (form : SimpleFormula v p) : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0 := by
    have a := simple_action v p hp sz form
    subst d
    rcases hp with rfl|rfl
    · exact no_fixed v fixed26 a
    exact no_fixed v fixed248 a
  rw [rank b c h,h1 b c h (f _ (expanded u b) size formula)]
  exact BaseField.simple u b p hp size deg formula

end
end ACSP.Hurwitz.Extension
