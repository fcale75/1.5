import ACSP.SnapperKoszul
import Mathlib.Algebra.Group.ForwardDiff

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {G : Type}

variable (T : Tower X G) {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {d : ℕ}
    (b : ∀ n, (T.row n).finite p d 1)

include b in
theorem Tower.koszul_finite (l : List G) (n : ℕ) :
    ((T.koszul l).row n).finite p d (l.length+1) := by
  induction l generalizing n with
  | nil => exact b n
  | cons i l ih => exact ((T.koszul l).s i n).cone_finite (ih n) (ih (n+1))

include b in
theorem Tower.difference (l : List G) (n : ℕ) :
    ((T.koszul l).row n).total p d (l.length+1) =
    (-1 : ℤ)^l.length * (fwdDiff (1:ℕ))^[l.length] (fun t => (T.row t).total p d 1) n := by
  induction l generalizing n with
  | nil => simp [Tower.koszul]
  | cons i l ih =>
    have e := ((T.koszul l).s i n).total_cone
      (T.koszul_finite b l n) (T.koszul_finite b l (n+1))
    refine e.trans ?_
    rw [ih,ih,List.length_cons,pow_succ,Function.iterate_succ_apply']
    unfold fwdDiff
    ring

include b in
theorem Tower.difference_zero (l : List G)
    (cover : ∀ x : X, ∃ i ∈ l, ∃ V : X.Opens, x ∈ V ∧ ∀ W ≤ V, T.invertible i W) :
    (fwdDiff (1:ℕ))^[l.length] (fun t => (T.row t).total p d 1) = 0 := by
  funext n
  have ex : ((T.koszul l).row n).locallyExact := by
    intro x
    obtain ⟨i,hi,V,hx,fr⟩ := cover x
    exact ⟨V,hx,fun W hw => T.koszul_exact (fr W hw) hi n⟩
  have hz := ((T.koszul l).row n).vanishes p d (T.koszul_finite b l n) ex
  rw [T.difference b] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by decide))

end
end ACSP.Polarization.Snapper
