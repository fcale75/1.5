import ACSP.SnapperConeFormula
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {A B : Row X} (u : RowMap A B) {U : X.Opens}


theorem RowMap.commutes (i : ℕ) (v : Γ(A.M (i+1),U)) :
    (B.d i).app U ((u.f (i+1)).app U v) = (u.f i).app U ((A.d i).app U v) :=
  congrArg (fun f : A.M (i+1) ⟶ B.M i => f.app U v) (u.comm i)

def RowMap.invertible (U : X.Opens) : Prop :=
  ∀ i, Function.Bijective ((u.f i).app U)

theorem RowMap.solve (h : u.invertible U ∨ (A.exactOn U ∧ B.exactOn U))
    (i : ℕ) (x : Γ(B.M (i+1),U)) (y : Γ(A.M i,U))
    (z : (u.cone.d i).app U (pair x y) = 0) :
    ∃ v : Γ(A.M (i+1),U), ∃ w : Γ(B.M (i+2),U),
      (B.d (i+1)).app U w + (u.f (i+1)).app U v = x ∧ -((A.d i).app U v) = y := by
  have eq := u.cycle i x y z
  rcases h with inv | ⟨ha,hb⟩
  · obtain ⟨v,hv⟩ := (inv (i+1)).2 x
    refine ⟨v,0,by rw [map_zero,zero_add,hv],(inv i).1 ?_⟩
    rw [map_neg,← u.commutes,hv]
    exact (neg_eq_of_add_eq_zero_left ((add_comm _ _).trans eq))
  have lift : ∃ v, (A.d i).app U v = -y := by
    cases i with
    | zero => exact ⟨0,(zero_section A.zero _).trans (zero_section A.zero _).symm⟩
    | succ i =>
      apply (ha i _).mp
      rw [map_neg,u.tail_cycle i x y z,neg_zero]
  obtain ⟨v,hv⟩ := lift
  have close : (B.d i).app U (x - (u.f (i+1)).app U v) = 0 := by
    rw [map_sub,u.commutes,hv,map_neg,sub_neg_eq_add,eq]
  obtain ⟨w,hw⟩ := (hb i _).mp close
  exact ⟨v,w,by rw [hw,sub_add_cancel],by rw [hv,neg_neg]⟩

theorem RowMap.cone_exact (h : u.invertible U ∨ (A.exactOn U ∧ B.exactOn U)) :
    u.cone.exactOn U := by
  intro i z
  constructor
  · intro hz
    obtain ⟨x,y,rfl⟩ : ∃ x : Γ(B.M (i+1),U), ∃ y : Γ(A.M i,U), pair x y = z :=
      ⟨_,_,pair_split (M := B.M (i+1)) (N := A.M i) z⟩
    obtain ⟨v,w,hw,hv⟩ := u.solve h i x y hz
    exact ⟨pair w v,(u.formula i w v).trans (by rw [hw,hv])⟩
  rintro ⟨w,rfl⟩
  exact congrArg (fun f : u.cone.M (i+2) ⟶ u.cone.M i => f.app U w) (u.cone.comp i)

end
end ACSP.Polarization.Snapper
