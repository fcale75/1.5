import ACSP.DiagramGenerators

/-! # Positive twists of the diagram on a finite affine cover

Use a reference section o to measure every degree in the same space.
On an intersection containing chart i, twisting by m amounts to
multiplication by (sᵢ/sₒ)ᵐ.
-/
namespace ACSP.Polarization.Finiteness.Diagram
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    {ι : Type} [DecidableEq ι]
    {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

namespace Action
variable {t : Action ι k V} {u : Action ι k W}

def twist (t : Action ι k V) (M : Finset ι → Submodule k V) (o : ι) (m : ℕ)
    (J : Finset ι) : Submodule k V :=
  ⨆ i ∈ J, (M J).map (t.move (m • step o i))

theorem twist_mono (h : t.Coherent M) (o : ι) (m : ℕ) :
    Monotone (t.twist M o m) := by
  intro J K le
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (le hi) (Submodule.map_mono (h.mono le))

theorem twist_chart (h : t.Stable M) (o : ι) (m : ℕ)
    {J : Finset ι} {i : ι} (hi : i ∈ J) :
    t.twist M o m J = (M J).map (t.move (m • step o i)) := by
  apply le_antisymm _ (le_iSup₂ (f := fun i (_ : i ∈ J) => (M J).map (t.move (m • step o i))) i hi)
  refine iSup₂_le fun j _ => ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,h.iterate hi j hx m,?_⟩
  rw [← apply_add,← smul_add,step,step,step]
  rw [add_comm,sub_add_sub_cancel]

theorem mem_twist (h : t.Stable M) (o : ι) (m : ℕ)
    {J : Finset ι} {i : ι} (hi : i ∈ J) (x : V) :
    x ∈ t.twist M o m J ↔ t.move (m • step i o) x ∈ M J := by
  rw [twist_chart h o m hi]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [← apply_add,← smul_add,step,step,sub_add_sub_cancel,sub_self,smul_zero,apply_zero]
    exact hy
  · intro hx
    refine ⟨_,hx,?_⟩
    rw [← apply_add,← smul_add,step,step,sub_add_sub_cancel,sub_self,smul_zero,apply_zero]

variable {f : V →ₗ[k] W} (e : t.Equivariant u f)
include e

theorem twist_surj (h : t.Stable M) (g : u.Stable N)
    (s : ∀ J, J.Nonempty → (M J).map f = N J) (o : ι) (m : ℕ)
    (J : Finset ι) (ne : J.Nonempty) :
    (t.twist M o m J).map f = u.twist N o m J := by
  obtain ⟨i,hi⟩ := ne
  rw [twist_chart h o m hi,twist_chart g o m hi,← s J ⟨i,hi⟩,← Submodule.map_comp,
    ← Submodule.map_comp]
  exact congrArg (fun a : V →ₗ[k] W => (M J).map a) (LinearMap.ext (fun x => e.iterate o i x m))

theorem twist_kernel (h : t.Stable M) (o : ι) (m : ℕ) :
    fiber (t.twist M o m) f = t.twist (fiber M f) o m := by
  funext J
  by_cases ne : J.Nonempty
  · obtain ⟨i,hi⟩ := ne
    ext x
    change x ∈ t.twist M o m J ∧ f x = 0 ↔ _
    rw [mem_twist h o m hi,mem_twist (h.fiber_stable e) o m hi]
    change _ ∧ f x = 0 ↔ _ ∧ f _ = 0
    rw [e.iterate]
    constructor
    · exact fun hx => ⟨hx.1,by rw [hx.2,map_zero]⟩
    · exact fun hx => ⟨hx.1,by rw [← u.undo (m • step i o) (f x),hx.2,map_zero]⟩
  · simp [fiber,twist,Finset.not_nonempty_iff_eq_empty.mp ne]

end Action
end
end ACSP.Polarization.Finiteness.Diagram
