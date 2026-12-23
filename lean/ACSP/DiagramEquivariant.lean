import ACSP.DiagramAction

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

def Equivariant (t : Action ι k V) (u : Action ι k W) (f : V →ₗ[k] W) : Prop :=
  ∀ i j x, f (t.chart i j x) = u.chart i j (f x)

variable {f : V →ₗ[k] W}

theorem Equivariant.iterate (e : Equivariant t u f) (i j : ι) (x : V) (n : ℕ) :
    f (t.move (n • step i j) x) = u.move (n • step i j) (f x) := by
  induction n with
  | zero => rw [zero_smul,apply_zero,apply_zero]
  | succ n ih =>
    rw [succ_nsmul,add_comm,apply_add,apply_add]
    exact (e i j _).trans (congrArg (u.chart i j) ih)

theorem Stable.fiber_stable (h : t.Stable M) (e : Equivariant t u f) :
    t.Stable (fiber M f) := by
  rintro J i hi j x ⟨hx,eq⟩
  refine ⟨h J i hi j x hx,show f (t.chart i j x) = 0 from ?_⟩
  rw [e i j,show f x = 0 from eq,map_zero]

theorem Coherent.fiber_coherent [Finite ι] (h : t.Coherent M) (e : Equivariant t u f) :
    t.Coherent (fiber M f) where
  mono := fun _ _ le => inf_le_inf (h.mono le) le_rfl
  stable := h.stable.fiber_stable e
  localizes := by
    rintro J i hi j x ⟨hx,eq⟩
    obtain ⟨n,hn⟩ := h.localizes J i hi j x hx
    exact ⟨n,hn,show f _ = 0 by rw [e.iterate,show f x = 0 from eq,map_zero]⟩
  finite := fun i => Operators.subspace (t.chart i) (t.commute_chart i)
    (h.stable {i} i (Finset.mem_singleton_self _)) (h.finite i)
    (h.stable.fiber_stable e {i} i (Finset.mem_singleton_self _)) inf_le_left

theorem Stable.image (h : t.Stable M) (e : Equivariant t u f) :
    u.Stable (fun J => (M J).map f) := by
  rintro J i hi j _ ⟨x,hx,rfl⟩
  exact ⟨_,h J i hi j x hx,e i j x⟩

end Action

end Diagram
end
end ACSP.Polarization.Finiteness
