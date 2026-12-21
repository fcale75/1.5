import ACSP.ExtendLattice

/-!
# Evaluating a discrete character on a closed subgroup

A representative at an open level gives the value at a completion
point by evaluation at any sufficiently close rational element.
This description permits different levels for different vectors.
-/
namespace ACSP.Arithmetic
open Kernel Filter Topology
noncomputable section
variable {R E G k Y : Type} [Group R] [Group E] [Group G] [Field k] [TopologicalSpace E]
    {d : R →* E} {L W : Subgroup E}

def Near (d : R →* E) (x : E) := Filter.comap d (𝓝 x)

theorem has_points (dense : DenseRange d) (x : E) : NeBot (Near d x) := by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨u,sub,op,hu⟩ := mem_nhds_iff.mp hs
  obtain ⟨r,h⟩ := dense.exists_mem_open op ⟨x,hu⟩
  exact ⟨r,sub h⟩

theorem nearby (d : R →* E) (op : IsOpen (W : Set E)) (x : E) (hx : x ∈ W) :
    ∀ᶠ g in Near d x, d g ∈ W :=
  (tendsto_comap (f := d) (x := 𝓝 x)).eventually (op.eventually_mem hx)

theorem conjugate_near [IsTopologicalGroup E] (d : R →* E) (x : E) (a : R) :
    Tendsto (fun g => a⁻¹*g*a) (Near d x) (Near d ((d a)⁻¹*x*d a)) := by
  apply tendsto_comap_iff.mpr
  simp only [Function.comp_def,map_mul,map_inv]
  exact (tendsto_const_nhds.mul tendsto_comap).mul tendsto_const_nhds

def Represents (d : R →* E) (f : V L k) (v : R → k) : Prop :=
  ∀ x : L, ∀ᶠ g in Near d x.val, v g = f.val x

theorem Represents.unique {v : R → k} {f g : V L k} (dense : DenseRange d)
    (a : Represents d f v) (b : Represents d g v) : f = g := by
  apply Subtype.ext
  funext x
  have := has_points dense x.val
  obtain ⟨_,h,t⟩ := ((a x).and (b x)).exists
  exact h.symm.trans t

theorem represents_on (d : R →* E) (op : IsOpen (W : Set E)) (sub : L ≤ W)
    (f : V W k) {v : R → k} (eq : ∀ g, ∀ h : d g ∈ W, v g = f.val ⟨d g,h⟩) :
    Represents d (Levels.restrict sub f) v := by
  intro x
  let y : W := ⟨x.val,sub x.property⟩
  have o : IsOpen (W.subtype '' (f.val ⁻¹' {f.val y})) :=
    op.isOpenMap_subtype_val _ (f.property.2.isOpen_fiber _)
  apply ((tendsto_comap (f := d) (x := 𝓝 x.val)).eventually
    (o.eventually_mem ⟨y,rfl,rfl⟩)).mono
  rintro g ⟨a,ha,h⟩
  have hg : d g ∈ W := h ▸ a.property
  exact (eq g hg).trans ((congrArg f.val (show (⟨d g,hg⟩ : W) = a from Subtype.ext h.symm)).trans ha)

variable [AddCommGroup Y] [Module k Y] (v : R → Y →ₗ[k] k)

theorem linear_limit (dense : DenseRange d)
    (ex : ∀ y, ∃ f : V L k, Represents d f (fun g => v g y)) :
    ∃ T : Y →ₗ[k] V L k, ∀ y, Represents d (T y) (fun g => v g y) := by
  choose f hf using ex
  refine ⟨{toFun := f, map_add' := ?_,map_smul' := ?_},hf⟩
  · intro y z
    apply Represents.unique dense (hf _)
    intro x
    filter_upwards [hf y x,hf z x] with a hy hz
    rw [map_add,hy,hz]
    rfl
  · intro c y
    apply Represents.unique dense (hf _)
    intro x
    filter_upwards [hf y x] with a hy
    rw [map_smul,hy]
    rfl

end
end ACSP.Arithmetic
