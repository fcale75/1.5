import ACSP.CoverComplexFlasque

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

variable [TopCat.Presheaf.IsFlasque M.presheaf] [CharP k 2]
    {n : ℕ} {x : family p W M}

theorem kill (hx : x ∈ cycles p W M (n+1)) {S : Finset ι} (i : ι)
    (h : ∀ j ∈ S, away p W M x j) :
    ∃ b ∈ faces p W M n, ∀ j ∈ insert i S, away p W M (x - diff p W M b) j := by
  obtain ⟨b,hb,hz,step⟩ := extend n i h
  refine ⟨b,hb,fun j hj => ?_⟩
  rcases Finset.mem_insert.mp hj with rfl|old
  · intro J U a l
    by_cases eq : J.card = n+1
    · unfold entry
      rw [Pi.sub_apply,map_sub,sub_eq_zero]
      refine (inserted_sum p W M hx eq a l).symm.trans
        (Eq.trans ?_ (entry_diff p W M b J a).symm)
      refine Finset.sum_congr rfl fun z hz => ?_
      exact (step _ (by rw [Finset.card_erase_of_mem hz,eq];omega) U _ l).symm
    · unfold entry
      rw [Pi.sub_apply,hx.1 J eq,diff_faces p W M n hb J eq,sub_zero,map_zero]
  exact (h j old).sub (hz j old).differential

theorem flasque_bound [Fintype ι] (n : ℕ) : cycles p W M (n+1) ≤ boundaries p W M n := by
  intro x hx
  have aux (S : Finset ι) :
      ∃ b ∈ faces p W M n, ∀ i ∈ S, away p W M (x - diff p W M b) i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨b,hb,van⟩ := ih
      have e : x - diff p W M b ∈ cycles p W M (n+1) := by
        refine ⟨Submodule.sub_mem _ hx.1 (diff_faces p W M n hb),?_⟩
        exact show diff p W M (x - diff p W M b) = 0 by
          rw [map_sub,show diff p W M x = 0 from hx.2,square,sub_zero]
      obtain ⟨a,ha,v⟩ := kill p W M e i van
      exact ⟨b+a,Submodule.add_mem _ hb ha,by rw [map_add,← sub_sub]; exact v⟩
  obtain ⟨b,hb,h⟩ := aux Finset.univ
  refine ⟨b,hb,Eq.symm (sub_eq_zero.mp ?_)⟩
  funext J
  by_cases e : J.card = n+1
  · obtain ⟨i,m⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    exact (entry_self p W M _ _).symm.trans (h i (Finset.mem_univ _) J _ le_rfl (patch_le W m))
  · rw [Pi.sub_apply,hx.1 J e,diff_faces p W M n hb J e,sub_zero];rfl

end
end ACSP.Polarization.Finiteness.CoverComplex
