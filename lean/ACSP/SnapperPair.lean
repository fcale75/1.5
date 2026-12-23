import ACSP.SnapperCycles
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {U : X.Opens}

def pair (x : Γ(M,U)) (y : Γ(N,U)) : Γ(M ⊞ N,U) :=
  (biprod.inl : M ⟶ M ⊞ N).app U x + (biprod.inr : N ⟶ M ⊞ N).app U y

theorem pair_fst (x : Γ(M,U)) (y : Γ(N,U)) :
    (biprod.fst : M ⊞ N ⟶ M).app U (pair x y) = x := by
  rw [pair,map_add]
  change (biprod.inl ≫ (biprod.fst : M ⊞ N ⟶ M)).app U x +
    (biprod.inr ≫ (biprod.fst : M ⊞ N ⟶ M)).app U y = x
  rw [biprod.inl_fst,biprod.inr_fst]
  exact add_zero x

theorem pair_snd (x : Γ(M,U)) (y : Γ(N,U)) :
    (biprod.snd : M ⊞ N ⟶ N).app U (pair x y) = y := by
  rw [pair,map_add]
  change (biprod.inl ≫ (biprod.snd : M ⊞ N ⟶ N)).app U x +
    (biprod.inr ≫ (biprod.snd : M ⊞ N ⟶ N)).app U y = y
  rw [biprod.inl_snd,biprod.inr_snd]
  exact zero_add y

theorem pair_split (z : Γ(M ⊞ N,U)) :
    pair ((biprod.fst : M ⊞ N ⟶ M).app U z) ((biprod.snd : M ⊞ N ⟶ N).app U z) = z := by
  change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N).app U z = z
  rw [biprod.total]
  rfl

theorem zero_section (z : IsZero M) (x : Γ(M,U)) : x = 0 :=
  congrArg (fun f : M ⟶ M => f.app U x) (z.eq_of_src (𝟙 _) 0)

end
end ACSP.Polarization.Snapper
