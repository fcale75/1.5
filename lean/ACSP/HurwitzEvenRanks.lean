import ACSP.HurwitzFullMinor
import ACSP.HurwitzOrigin

/-! # Ranks on the twisted even functions

All dimensions in this file are over the prime field. At 3 and 5
one coefficient takes two and four bits respectively. Evaluation at
the origin detects every cohomology class by the difference of the
two generator values.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module groupCohomology
noncomputable section

variable {n r : ℕ} {V : Rep.{0} F H} (b : Basis (Fin n) F V) (hr : r ≤ n)

theorem full_free (p : ℕ) (hp : p = 3 ∨ p = 5) (size : count p = n)
    (a : Action V (data p) (readBits b)) :
    ∀ v : V, V.ρ A v = v → V.ρ B v = v → v = 0 := by
  subst n
  rcases hp with rfl|rfl
  · exact no_fixed b fixed28 a
  exact no_fixed b fixed252 a

def augmented := (stack V).prod (originPair V (originMap b hr))

theorem even_ranks (p : ℕ) (hp : p = 3 ∨ p = 5) (size : count p = n)
    (deg : Formula.degree p = r) (h : FullFormula b p) :
    (matrix V b).rank = n-r ∧
    finrank F (augmented b hr).range = n+r ∧
    finrank F (H1 V) = r ∧
    (differenceAtZero V (originMap b hr)).ker = (cob V).range := by
  let : FiniteDimensional F V := Module.Finite.of_basis b
  have nv := finrank_eq_card_basis b
  rw [Fintype.card_fin] at nv
  have nr : finrank F (Fin r → F) = r := by rw [finrank_pi,Fintype.card_fin]
  have a := full_action b p hp size h
  have free := full_free b p hp size a
  have eq : (matrix V b).rank = finrank F (stack V).range := by
    rw [matrix, Matrix.rank_eq_finrank_range_toLin _ (Pi.basis (fun _ : Row => b))
      (Pi.basis (fun _ : Gen => b)),Matrix.toLin_toMatrix]
  have low := full_lower b p hp size a
  rw [width,size,deg] at low
  obtain ⟨same,diag⟩ := origin_checks p hp
  rw [size,deg] at same
  rw [deg] at diag
  have s := same_origin b hr _ a same
  have d := diag_origin b hr _ a diag
  have l := lift_origin b hr p hp deg a
  have u := extra_rank (stack V) _ (two_values V _ s d l)
  rw [finrank_prod,nr] at u
  obtain ⟨rank,ker⟩ := rank_and_kernel V _ free s l (by omega)
  have e := rank_formula V b free
  rw [Fintype.card_fin] at e
  exact ⟨by omega,u.trans (by omega),by omega,ker⟩

theorem even_three (b : Basis (Fin 28) F V) (h : FullFormula b 3) :
    (matrix V b).rank = 26 ∧
    finrank F (augmented b (show 2 ≤ 28 by decide)).range = 30 ∧
    finrank F (H1 V) = 2 ∧
    (differenceAtZero V (originMap b (show 2 ≤ 28 by decide))).ker = (cob V).range :=
  even_ranks b (show 2 ≤ 28 by decide) 3 (.inl rfl) rfl rfl h

theorem even_five (b : Basis (Fin 252) F V) (h : FullFormula b 5) :
    (matrix V b).rank = 248 ∧
    finrank F (augmented b (show 4 ≤ 252 by decide)).range = 256 ∧
    finrank F (H1 V) = 4 ∧
    (differenceAtZero V (originMap b (show 4 ≤ 252 by decide))).ker = (cob V).range :=
  even_ranks b (show 4 ≤ 252 by decide) 5 (.inr rfl) rfl rfl h

end
end ACSP.Hurwitz.Machine
