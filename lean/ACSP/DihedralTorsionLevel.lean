import ACSP.DihedralCommonCompletion

/-! # The open subgroup preserving the kernel of the isogeny -/
namespace ACSP.Arithmetic.Dihedral
open Levels Principal
noncomputable section
variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] 
    {q : Hat Γ →* G} {J : Subgroup Γ} {b : J →* Γ}
variable {M : Type} [AddCommGroup M]

def torsionLevel [Finite M] (π : G →* Equiv.Perm M)
    (lc : ∀ x, IsLocallyConstant (fun g => π g x)) (L : AddSubgroup M) : OpenSubgroup G where
  carrier := {g | ∀ x ∈ L, π g x ∈ L}
  one_mem' := by
    intro x h
    rw [map_one]
    exact h
  mul_mem' := by
    intro g h hg hh x hx
    rw [map_mul]
    exact hg _ (hh x hx)
  inv_mem' := by
    intro g hg x hx
    let f : L → L := fun y => ⟨π g y.val,hg _ y.property⟩
    have inj : Function.Injective f := fun _ _ h =>
      Subtype.ext ((π g).injective (congrArg Subtype.val h))
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
    have e : π g y.val = x := congrArg Subtype.val hy
    rw [← e,map_inv]
    change (π g).symm ((π g) y.val) ∈ L
    rw [Equiv.symm_apply_apply]
    exact y.property
  isOpen' := by
    have eq : {g | ∀ x ∈ L, π g x ∈ L} = ⋂ x : L, {g | π g x.val ∈ L} := by
      ext g
      simp
    rw [eq]
    exact isOpen_iInter_of_finite fun x => lc x.val (L : Set M)

end
end ACSP.Arithmetic.Dihedral
