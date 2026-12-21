import ACSP.IntegralKernelChange

/-! # Two integral groups in the same rational group

Pass through the pairs of integral elements giving the same rational
point. This allows unrelated integral bases and matrix sizes. -/
namespace ACSP.Arithmetic.Principal
noncomputable section
variable {G Γ Δ T S : Type} [Group G] [Group Γ] [Group Δ]
    (i : Γ →* G) (j : Δ →* G)

def commonGroup : Subgroup (Γ × Δ) where
  carrier := {x | i x.1 = j x.2}
  one_mem' := (map_one i).trans (map_one j).symm
  mul_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ (h : i x = j y) (e : i z = j w)
    change i (x*z) = j (y*w)
    rw [map_mul,map_mul,h,e]
  inv_mem' := by
    rintro ⟨x,y⟩ (h : i x = j y)
    change i x⁻¹ = j y⁻¹
    rw [map_inv,map_inv,h]

variable [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    (A : Γ →* Module.End ℤ (T → ℤ)) (B : Δ →* Module.End ℤ (S → ℤ))

def refines : Prop :=
  ∀ n, ∃ m, ∀ x ∈ (subgroup A m).toSubgroup,
    ∃ y ∈ (subgroup B n).toSubgroup, i x = j y

theorem common_kernel (hi : Function.Injective i) (hj : Function.Injective j)
    (ab : refines i j A B) (ba : refines j i B A) :
    Nonempty ((projection A).ker ≃ₜ* (projection B).ker) := by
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
  let C := A.comp p
  have mem (n : ℕ+) (x : H) : x ∈ (subgroup C n).toSubgroup ↔
      p x ∈ (subgroup A n).toSubgroup := by rw [test,test]; rfl
  have l : Nonempty ((projection C).ker ≃ₜ* (projection A).ker) := by
    apply change_kernel p A C ip (fun n => ⟨n,fun x => (mem n x).mp⟩)
    intro n
    obtain ⟨m,h⟩ := ab n
    refine ⟨m*n,?_⟩
    intro x hx
    obtain ⟨y,_,e⟩ := h x (refine_level A (dvd_mul_right _ _) hx)
    let z : H := ⟨(x,y),e⟩
    exact ⟨z,(mem n z).mpr (refine_level A (dvd_mul_left _ _) hx),rfl⟩
  have r : Nonempty ((projection C).ker ≃ₜ* (projection B).ker) := by
    apply change_kernel q B C iq
    · intro n
      obtain ⟨m,h⟩ := ab n
      refine ⟨m,?_⟩
      intro z hz
      obtain ⟨y,hy,e⟩ := h (p z) ((mem m z).mp hz)
      rwa [hj ((ep z).symm.trans e)]
    intro n
    obtain ⟨m,h⟩ := ba n
    refine ⟨m,?_⟩
    intro y hy
    obtain ⟨x,hx,e⟩ := h y hy
    let z : H := ⟨(x,y),e.symm⟩
    exact ⟨z,(mem n z).mpr hx,rfl⟩
  exact ⟨l.some.symm.trans r.some⟩

end
end ACSP.Arithmetic.Principal
