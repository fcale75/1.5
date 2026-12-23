import ACSP.SnapperCone
import ACSP.SnapperPair
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {A B : Row X} (u : RowMap A B) {U : X.Opens}

theorem RowMap.formula (i : ℕ) (x : Γ(B.M (i+2),U)) (y : Γ(A.M (i+1),U)) :
    (u.cone.d (i+1)).app U (pair x y) =
      pair ((B.d (i+1)).app U x + (u.f (i+1)).app U y) (-((A.d i).app U y)) := by
  let b := B.d (i+1)
  let a := A.d i
  let f := u.f (i+1)
  let q : B.M (i+2) ⊞ A.M (i+1) ⟶ B.M (i+1) := biprod.fst ≫ b + biprod.snd ≫ f
  let r : B.M (i+2) ⊞ A.M (i+1) ⟶ A.M i := -(biprod.snd ≫ a)
  change (biprod.lift q r).app U (pair x y) = _
  rw [← pair_split ((biprod.lift q r).app U (pair x y))]
  change pair ((biprod.lift q r ≫ biprod.fst).app U (pair x y))
    ((biprod.lift q r ≫ biprod.snd).app U (pair x y)) = _
  rw [biprod.lift_fst,biprod.lift_snd]
  change pair (b.app U ((biprod.fst : B.M (i+2) ⊞ A.M (i+1) ⟶ _).app U (pair x y)) +
    f.app U ((biprod.snd : B.M (i+2) ⊞ A.M (i+1) ⟶ _).app U (pair x y)))
    (-a.app U ((biprod.snd : B.M (i+2) ⊞ A.M (i+1) ⟶ _).app U (pair x y))) = _
  rw [pair_fst,pair_snd]

set_option backward.isDefEq.respectTransparency false
theorem RowMap.cycle (i : ℕ) (x : Γ(B.M (i+1),U)) (y : Γ(A.M i,U))
    (h : (u.cone.d i).app U (pair x y) = 0) :
    (B.d i).app U x + (u.f i).app U y = 0 := by
  cases i with
  | zero => exact zero_section B.zero _
  | succ i =>
    have eq := (u.formula i x y).symm.trans h
    have t := congrArg ((biprod.fst : B.M (i+1) ⊞ A.M i ⟶ B.M (i+1)).app U) eq
    rwa [pair_fst,map_zero] at t

theorem RowMap.tail_cycle (i : ℕ) (x : Γ(B.M (i+2),U)) (y : Γ(A.M (i+1),U))
    (h : (u.cone.d (i+1)).app U (pair x y) = 0) : (A.d i).app U y = 0 := by
  have eq := (u.formula i x y).symm.trans h
  have t := congrArg ((biprod.snd : B.M (i+1) ⊞ A.M i ⟶ A.M i).app U) eq
  rwa [pair_snd,map_zero,neg_eq_zero] at t

end
end ACSP.Polarization.Snapper
