import ACSP.LocalClassAction

/-! # Locally constant irreducible subspaces on the adelic group -/
namespace ACSP.ClassSet
open Weil DoubleCoset
noncomputable section
variable {A G K : Type} [Group A] [Group G] [Field K]
    {j : G →* A} {Γ V : Subgroup A}
    (normal : ∀ g, j g ∈ Subgroup.normalizer (V : Set A))
local notation "Y" => Classes Γ V → K


open Topology Filter

theorem class_smooth [TopologicalSpace A] [IsTopologicalGroup A]
    (op : IsOpen (V : Set A)) (f : Y) : IsLocallyConstant (pullClass Γ V K f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : x⁻¹*x ∈ V := by rw [inv_mul_cancel]; exact V.one_mem
  filter_upwards [(continuous_const.mul continuous_id).continuousAt (op.mem_nhds h)] with y hy
  apply congrArg f
  exact (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,x⁻¹*y,hy,by simp⟩).symm

variable {W : Submodule K (Classes Γ V → K)}
local notation "P" => pullClass Γ V K
local notation "ω" => localAction Γ K normal

theorem stable_pull (st : Stable ω W) : Stable (action K j) (W.map P) := by
  rintro g _ ⟨f,hf,rfl⟩
  exact ⟨_,st g f hf,action_pull normal g f⟩

theorem simple_pull
    (simple : ∀ Z ≤ W, Stable ω Z → Z ≠ ⊥ → Z = W)
    (U : Submodule K (A → K)) (sub : U ≤ W.map P) (us : Stable (action K j) U)
    (nz : U ≠ ⊥) : U = W.map P := by
  have eq : U.comap P = W := by
    apply simple
    · intro f hf
      obtain ⟨g,hg,e⟩ := sub (show P f ∈ U from hf)
      exact pullClass_injective e ▸ hg
    · intro g f hf
      rw [Submodule.mem_comap,action_pull]
      exact us g _ hf
    obtain ⟨x,hx,n⟩ := (Submodule.ne_bot_iff _).mp nz
    obtain ⟨f,_,rfl⟩ := sub hx
    exact (Submodule.ne_bot_iff _).mpr ⟨f,hx,fun e => n (by rw [e,map_zero])⟩
  apply le_antisymm sub
  rw [← eq]
  rintro _ ⟨f,hf,rfl⟩
  exact hf

end
end ACSP.ClassSet
