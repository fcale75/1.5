import ACSP.SnapperPair
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {P : X.Modules} (a : M ⟶ L) (b : N ⟶ P) {U : X.Opens}

theorem pair_map (x : Γ(M,U)) (y : Γ(N,U)) :
    (biprod.map a b).app U (pair x y) = pair (a.app U x) (b.app U y) := by
  rw [pair,map_add]
  change (biprod.inl ≫ biprod.map a b).app U x + (biprod.inr ≫ biprod.map a b).app U y = _
  rw [biprod.inl_map,biprod.inr_map]
  rfl

theorem pair_map_bijective (ha : Function.Bijective (a.app U)) (hb : Function.Bijective (b.app U)) :
    Function.Bijective ((biprod.map a b).app U) := by
  constructor
  · intro x y eq
    rw [← pair_split x,← pair_split y,pair_map,pair_map] at eq
    have h₁ := congrArg ((biprod.fst : L ⊞ P ⟶ L).app U) eq
    have h₂ := congrArg ((biprod.snd : L ⊞ P ⟶ P).app U) eq
    rw [pair_fst,pair_fst] at h₁
    rw [pair_snd,pair_snd] at h₂
    exact (pair_split x).symm.trans ((congrArg₂ (fun t u => pair t u) (ha.1 h₁) (hb.1 h₂)).trans
      (pair_split y))
  intro z
  obtain ⟨x,hx⟩ := ha.2 ((biprod.fst : L ⊞ P ⟶ L).app U z)
  obtain ⟨y,hy⟩ := hb.2 ((biprod.snd : L ⊞ P ⟶ P).app U z)
  exact ⟨pair x y,by rw [pair_map,hx,hy,pair_split]⟩

theorem pair_map_comp {R S : X.Modules} (c : L ⟶ R) (d : P ⟶ S) :
    biprod.map a b ≫ biprod.map c d = biprod.map (a ≫ c) (b ≫ d) := by
  apply biprod.hom_ext <;> simp

end
end ACSP.Polarization.Snapper
