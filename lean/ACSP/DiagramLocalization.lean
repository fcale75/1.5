import ACSP.DiagramEquivariant

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

namespace Action
variable {t : Action ι k V} {u : Action ι k W}

theorem Localizes.subset {P : Finset ι → Submodule k V} (l : t.Localizes M)
    (mono : Monotone P) (stable : t.Stable P) (sub : ∀ i : ι, M {i} ≤ P {i})
    (J : Finset ι) (ne : J.Nonempty) : M J ≤ P J := by
  induction J using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ne)
  | @insert j J _ ih =>
    rcases J.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact sub j
    intro x hx
    obtain ⟨n,hn⟩ := l J i hi j x hx
    have m := mono (Finset.subset_insert j J) (ih ⟨i,hi⟩ hn)
    have a := stable.iterate (Finset.mem_insert_self j J) i m n
    rw [show step j i = -step i j from (neg_sub _ _).symm,smul_neg,undo] at a
    exact a

theorem Coherent.surject {f : V →ₗ[k] W} (h : t.Coherent M) (g : u.Coherent N)
    (e : Equivariant t u f) (onto : ∀ i : ι, (M {i}).map f = N {i})
    (J : Finset ι) (ne : J.Nonempty) : (M J).map f = N J := by
  have l : u.Localizes (fun I => (M I).map f) := by
    rintro I i hi j _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := h.localizes I i hi j x hx
    exact ⟨n,_,hn,e.iterate i j x n⟩
  exact le_antisymm (l.subset g.mono g.stable (fun i => (onto i).le) J ne)
    (g.localizes.subset (fun _ _ le => Submodule.map_mono (h.mono le))
      (h.stable.image e) (fun i => (onto i).ge) J ne)

theorem Coherent.extend (h : t.Coherent M) (i j : ι) {x : V} (hx : x ∈ M {i}) :
    ∃ n : ℕ, ∀ r ≥ n, t.move (r • step j i) x ∈ M {j} := by
  obtain ⟨n,hn⟩ := h.localizes {j} j (Finset.mem_singleton_self _) i x
    (h.mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hx)
  refine ⟨n,fun r le => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_smul,add_comm,apply_add]
  exact h.stable.iterate (Finset.mem_singleton_self _) i hn m

end Action

end Diagram
end
end ACSP.Polarization.Finiteness
