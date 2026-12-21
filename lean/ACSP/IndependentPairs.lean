import ACSP.PairStabilizer
import ACSP.ScalarCore

/-!
# The operators on the two pairs perpendicular to the axis

An element preserving projection to the last pair commutes with
the action on that pair. In particular we have the shears in the
first two variables and simultaneous dilation of them.
-/
namespace ACSP.Sp
open Matrix Hermitian.QuaternionModel Shear Slices
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]
    {a : SpecialLinearGroup (Fin 2) P →* GroupSp (Fin 3) P}

theorem ActsOnPair.prefix (h : ActsOnPair 2 a) (g : SpecialLinearGroup (Fin 2) P)
    (x : Vec (Fin 3) P) : prefixVec (n := 2) (act (a g) x) = prefixVec (n := 2) x := by
  have eq (i : Fin 2) : pairAt i.castSucc (act (a g) x) = pairAt i.castSucc x := by
    rw [h,ite_eq_right (show i.castSucc ≠ 2 from Fin.castSucc_ne_last i)]
  funext i
  rcases i with i|i
  · exact congrFun (eq i) 0
  exact congrFun (eq i) 1

theorem ActsOnPair.commutes (h : ActsOnPair 2 a) (g : SpecialLinearGroup (Fin 2) P)
    (u : GroupSp (Fin 3) P) (fix : ∀ x, pairAt 2 (act u x) = pairAt 2 x) :
    Commute (a g) u := by
  obtain ⟨s,rfl⟩ := (extendPair_range (n := 2) u).mpr fix
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  change act (a g * extendPair 2 P s) (basis P i) = act (extendPair 2 P s * a g) (basis P i)
  rw [act_mul,act_mul]
  apply (separate 2 P).injective
  apply Prod.ext
  · change prefixVec (act (a g) _) = prefixVec (act (extendPair 2 P s) _)
    rw [h.prefix,extendPair_act,extendPair_act,prefix_append,prefix_append,h.prefix]
  change pairAt 2 (act (a g) _) = pairAt 2 (act (extendPair 2 P s) _)
  rw [h,fix,fix,h]

def dilateOthers (r : Pˣ) : GroupSp (Fin 3) P := levi (gramMatrix ![r,r,1])

theorem ActsOnPair.dilate (h : ActsOnPair 2 a) (g : SpecialLinearGroup (Fin 2) P) (r : Pˣ) :
    Commute (a g) (dilateOthers r) := by
  apply h.commutes
  intro x
  simp [pairAt,dilateOthers,torus_left,torus_right]

theorem ActsOnPair.shear (h : ActsOnPair 2 a) (g : SpecialLinearGroup (Fin 2) P)
    (i j : Fin 2) (r : P) :
    Commute (a g) (upper (Shear.row i.castSucc j.castSucc r) (row_symmetric _ _ _)) := by
  apply h.commutes
  intro x
  obtain ⟨y,z,rfl⟩ := split x
  rw [upper_act]
  have hi : (2 : Fin 3) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have hj : (2 : Fin 3) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp [pairAt,Shear.row,add_mulVec,mulVec,Ne.symm hi,Ne.symm hj]

end
end ACSP.Sp
