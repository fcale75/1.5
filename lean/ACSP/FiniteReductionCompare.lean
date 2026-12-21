import ACSP.FiniteReductionChange
import ACSP.CommonIntegralLevel

/-! # Comparing reduction maps on an affine model with a faithful linear realization -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section

namespace Reductions
variable {G Γ Δ S : Type} [Group G] [Group Γ] [Group Δ]
    (i : Γ →* G) (j : Δ →* G)
    [Fintype S] [DecidableEq S] (A : Reductions Γ) (B : Δ →* Module.End ℤ (S → ℤ))

def ofMatrix : Reductions Δ where
  level := subgroup B
  refine_level h := Principal.refine_level B h

theorem compare (hi : Function.Injective i) (hj : Function.Injective j)
    (ab : ∀ n, ∃ m, ∀ x ∈ (A.level m).toSubgroup, ∃ y ∈ (subgroup B n).toSubgroup, i x = j y)
    (ba : ∀ n, ∃ m, ∀ y ∈ (subgroup B m).toSubgroup, ∃ x ∈ (A.level n).toSubgroup, j y = i x) :
    Nonempty (A.projection.ker ≃ₜ* (Principal.projection B).ker) := by
  let H := commonGroup i j
  let p : H →* Γ := (MonoidHom.fst Γ Δ).comp H.subtype
  let q : H →* Δ := (MonoidHom.snd Γ Δ).comp H.subtype
  have ep (x : H) : i (p x) = j (q x) := x.property
  have ip : Function.Injective p := by
    intro x y h
    exact Subtype.ext (Prod.ext h (hj ((ep x).symm.trans ((congrArg i h).trans (ep y)))))
  have iq : Function.Injective q := by
    intro x y h
    exact Subtype.ext (Prod.ext (hi ((ep x).trans ((congrArg j h).trans (ep y).symm))) h)
  let D := B.comp q
  have mem (n : ℕ+) (x : H) : x ∈ (subgroup D n).toSubgroup ↔
      q x ∈ (subgroup B n).toSubgroup := by rw [test,test]; rfl
  have right : Nonempty ((Principal.projection D).ker ≃ₜ* (Principal.projection B).ker) := by
    apply change_kernel q B D iq (fun n => ⟨n,fun x => (mem n x).mp⟩)
    intro n
    obtain ⟨m,h⟩ := ba n
    refine ⟨m*n,?_⟩
    intro y hy
    obtain ⟨x,_,e⟩ := h y (Principal.refine_level B (dvd_mul_right _ _) hy)
    let z : H := ⟨(x,y),e.symm⟩
    exact ⟨z,(mem n z).mpr (Principal.refine_level B (dvd_mul_left _ _) hy),rfl⟩
  have left : Nonempty ((ofMatrix D).projection.ker ≃ₜ* A.projection.ker) := by
    apply restrict_kernel p A (ofMatrix D) ip
    · intro n
      obtain ⟨m,h⟩ := ba n
      refine ⟨m,?_⟩
      intro z hz
      obtain ⟨x,hx,e⟩ := h (q z) ((mem m z).mp hz)
      rwa [hi ((ep z).trans e)]
    intro n
    obtain ⟨m,h⟩ := ab n
    refine ⟨m,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := h x hx
    let z : H := ⟨(x,y),e⟩
    exact ⟨z,(mem n z).mpr hy,rfl⟩
  exact ⟨left.some.symm.trans right.some⟩

end Reductions
end
end ACSP.Arithmetic.Principal
