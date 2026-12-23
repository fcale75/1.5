import ACSP.DiagramCochains

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

theorem diff_mem (mono : Monotone M) {n : ℕ} {x : Finset ι → V} (hx : x ∈ cochains M n) :
    diff (k := k) x ∈ cochains M (n+1) := by
  constructor
  · intro J
    exact (M J).sum_mem fun i _ => mono (Finset.erase_subset i _) (hx.1 _)
  · intro J h
    change ∑ i ∈ J, x (J.erase i) ≠ 0 at h
    obtain ⟨i,hi,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have a := (hx.2 _ ne).2
    rw [Finset.card_erase_of_mem hi] at a
    have b := Finset.card_pos.mpr (show J.Nonempty from ⟨i,hi⟩)
    exact ⟨⟨i,hi⟩,by omega⟩

variable [CharP k 2]

theorem shift (mono : Monotone M) (f : V →ₗ[k] W)
    (sur : ∀ J, J.Nonempty → (M J).map f = N J) (n : ℕ)
    (free : small M n) (rel : small (fiber M f) (n+1)) : small N n := by
  let a : (Finset ι → V) →ₗ[k] (Finset ι → W) := act f
  let d : (Finset ι → V) →ₗ[k] (Finset ι → V) := diff
  let Z := cochains M (n+1) ⊓ LinearMap.ker (a.comp d)
  let B := cochains (fiber M f) (n+1)
  have sub : B ≤ Z := by
    intro x hx
    rw [show B = _ from fiber_cochains M f (n+1)] at hx
    refine ⟨hx.1,show act f (diff (k := k) x) = 0 from ?_⟩
    rw [← commute,show act f x = 0 from hx.2,map_zero]
  have h : FiniteModulo (Z.map d) (B.map d) := by
    apply FiniteModulo.mono rel _ le_rfl
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,square x⟩
    rw [fiber_cochains]
    exact ⟨diff_mem mono hx.1,hx.2⟩
  have l := h.lift sub
  have u : FiniteModulo (Z ⊓ LinearMap.ker d) (boundaries M n) :=
    FiniteModulo.mono free (inf_le_inf_right _ inf_le_left) le_rfl
  have m := (l.trans ((u.mono le_rfl (le_sup_right (a := B))).of_sup le_sup_left))
  apply FiniteModulo.mono (m.map a)
  · intro y hy
    have hy' := hy.1
    rw [← cochain_map M N f sur] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'
    refine ⟨x,⟨hx,show act f (diff (k := k) x) = 0 from ?_⟩,rfl⟩
    rw [← commute]
    exact hy.2
  · rw [Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      rw [show B = _ from fiber_cochains M f (n+1)] at hx
      rw [show a x = 0 from hx.2]
      exact Submodule.zero_mem _
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨act f x,?_,commute f x⟩
      rw [← cochain_map M N f sur]
      exact ⟨x,hx,rfl⟩

end Diagram
end
end ACSP.Polarization.Finiteness
