import ACSP.OddMultiplicationCover
import Mathlib.Algebra.Colimit.Module

/-! # The directed system with terms H¹(X,[j]*L) for j odd -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology

def ratio {i j : OddIndex} (h : i ≤ j) : OddIndex :=
  (show ∃ a, j = a*i from h).choose

theorem ratio_eq {i j : OddIndex} (h : i ≤ j) : j = ratio h * i :=
  (show ∃ a, j = a*i from h).choose_spec

theorem ratio_unique {i j : OddIndex} (h : i ≤ j) (a : OddIndex) (e : j = a*i) :
    ratio h = a := by
  apply OddIndex.ext
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero i.nz)
    (congrArg OddIndex.n ((ratio_eq h).symm.trans e))

theorem ratio_mul {i j l : OddIndex} (h : i ≤ j) (r : j ≤ l) :
    ratio r * ratio h = ratio (h.trans r) :=
  (ratio_unique _ _ ((ratio_eq r).trans (by rw [_root_.mul_assoc,← ratio_eq h]))).symm

abbrev times (X : Over (Spec (CommRingCat.of k))) [GrpObj X] (j : OddIndex) :=
  ((𝟙 X)^j.n).left

theorem times_mul (i j : OddIndex) :
    times X i ≫ times X j = times X (i*j) := by
  change (((𝟙 X)^i.n) ≫ ((𝟙 X)^j.n)).left = _
  rw [comp_pow,Category.comp_id,← pow_mul]
  rfl

theorem step_eq {i j : OddIndex} (h : i ≤ j) :
    times X (ratio h) ≫ times X i = times X j := by
  rw [times_mul,← ratio_eq h]

theorem step_comp {i j l : OddIndex} (h : i ≤ j) (r : j ≤ l) :
    times X (ratio r) ≫ times X (ratio h) = times X (ratio (h.trans r)) := by
  rw [times_mul,ratio_mul]

abbrev bundle (L : X.left.Modules) (j : OddIndex) :=
  (Scheme.Modules.pullback (times X j)).obj L

variable [CharP k 2] {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    (L : X.left.Modules) (van : ∀ j : OddIndex, affineAcyclic (bundle L j))

abbrev H (i : OddIndex) := firstCohomology X.hom D (bundle L i)

def step (i j : OddIndex) (h : i ≤ j) : H D L i →ₗ[k] H D L j :=
  pullFirstOver (Over.w ((𝟙 X)^(ratio h).n)) D D (van j)
    (bundleTransition L (step_eq h))

theorem step_self (i : OddIndex) (x : H D L i) : step D L van i i le_rfl x = x := by
  have aux (f : X.left ⟶ X.left) (e : f = 𝟙 _) (hf : f ≫ X.hom = X.hom)
      (d : f ≫ times X i = times X i) :
      pullFirstOver hf D D (van i) (bundleTransition L d) x = x := by
    subst f
    rw [pullFirstOver_identity,transition_identity]
    erw [Iso.inv_hom_id_app,firstMap_identity]
  have eq : times X (ratio (le_refl i)) = 𝟙 _ := by
    rw [ratio_unique _ 1 (_root_.one_mul i).symm,times,OddIndex.n_one,pow_one]
    rfl
  exact aux _ eq _ _

theorem step_step {i j l : OddIndex} (h : i ≤ j) (r : j ≤ l) (x : H D L i) :
    step D L van j l r (step D L van i j h x) = step D L van i l (h.trans r) x := by
  have e := transition_composite L (step_eq (X := X) h) (step_comp h r) (step_eq r)
    (step_eq (h.trans r))
  refine (pullFirstOver_comp D D D (Over.w ((𝟙 X)^(ratio h).n))
    (Over.w ((𝟙 X)^(ratio r).n)) (Over.w ((𝟙 X)^(ratio (h.trans r)).n))
    (step_comp h r) (van j) (van l) _ _ x).trans ?_
  exact congrArg (fun a => pullFirstOver (Over.w ((𝟙 X)^(ratio (h.trans r)).n))
    D D (van l) a x) e

instance directed : DirectedSystem (H D L) (fun i j h => ⇑(step D L van i j h)) where
  map_self := step_self D L van
  map_map _ _ _ := step_step D L van

end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

