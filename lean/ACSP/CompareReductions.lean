import ACSP.AffineGroupConclusion

/-! # Comparing two families of finite reductions on a common subgroup -/
namespace ACSP.Arithmetic.Principal.Reductions
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section

variable {G Γ Δ : Type} [Group G] [Group Γ] [Group Δ]

def pull (B : Reductions Δ) (q : Γ →* Δ) : Reductions Γ where
  level n := (B.level n).comap q
  refine_level h := Subgroup.comap_mono (B.refine_level h)

theorem compare_families (i : Γ →* G) (j : Δ →* G) (A : Reductions Γ) (B : Reductions Δ)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ab : ∀ n, ∃ m, ∀ x ∈ (A.level m).toSubgroup, ∃ y ∈ (B.level n).toSubgroup, i x = j y)
    (ba : ∀ n, ∃ m, ∀ y ∈ (B.level m).toSubgroup, ∃ x ∈ (A.level n).toSubgroup, j y = i x) :
    Nonempty (A.projection.ker ≃ₜ* B.projection.ker) := by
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
  let D := B.pull q
  have right : Nonempty (D.projection.ker ≃ₜ* B.projection.ker) := by
    apply restrict_kernel q B D iq (fun n => ⟨n,fun _ h => h⟩)
    intro n
    obtain ⟨m,h⟩ := ba n
    refine ⟨m*n,?_⟩
    intro y hy
    obtain ⟨x,_,e⟩ := h y (B.refine_level (dvd_mul_right _ _) hy)
    let z : H := ⟨(x,y),e.symm⟩
    exact ⟨z,show y ∈ (B.level n).toSubgroup from B.refine_level (dvd_mul_left _ _) hy,rfl⟩
  have left : Nonempty (D.projection.ker ≃ₜ* A.projection.ker) := by
    apply restrict_kernel p A D ip
    · intro n
      obtain ⟨m,h⟩ := ba n
      refine ⟨m,?_⟩
      intro z hz
      obtain ⟨x,hx,e⟩ := h (q z) hz
      rwa [hi ((ep z).trans e)]
    intro n
    obtain ⟨m,h⟩ := ab n
    refine ⟨m,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := h x hx
    exact ⟨⟨(x,y),e⟩,hy,rfl⟩
  exact ⟨left.some.symm.trans right.some⟩

end
end ACSP.Arithmetic.Principal.Reductions
