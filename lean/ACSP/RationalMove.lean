import ACSP.Movement
import ACSP.Reflection

/-!
# The group argument of Proposition 4.1

Take two local factors H and W outside the prescribed places. W moves
the class away from the fixed space of the reflection. A torus in H
then detects a commutator. The output is a single exponent and open
conditions for the geometric construction of smaller subgroups.
-/
namespace ACSP.Detection
open Kernel Topology
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {Γ E A k : Type*} [Group Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group A] [TopologicalSpace A] [Field k] {p : E →* A} {j : Γ →* E}

/-- A rational approximation to c can obey extra open conditions at the
finite places, provided one is in their closure. -/
theorem approximate (dense : DenseRange j) (op : IsOpenMap p) (cont : Continuous p)
    (s : E) (c : p.ker) {Z : Set E} (near : Z ∈ 𝓝 (reflected s c).val)
    {D : Set A} (openD : IsOpen D) (acc : (1 : A) ∈ closure D) :
    ∃ γ : Γ, p (j γ) ∈ D ∧ ⁅j γ,s⁆ ∈ Z := by
  have continuous : Continuous (fun x : E => ⁅x,s⁆) := by
    simp only [commutatorElement_def]
    exact ((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const
  rw [reflected_val] at near
  obtain ⟨V,sub,o,hc⟩ := mem_nhds_iff.mp
    (continuous.continuousAt.preimage_mem_nhds (x := c.val) near)
  obtain ⟨_,⟨x,hx,rfl⟩,inD⟩ := mem_closure_iff.mp acc _ (op V o)
    ⟨c.val,hc,MonoidHom.mem_ker.mp c.property⟩
  obtain ⟨γ,hγ⟩ := dense.exists_mem_open (o.inter (openD.preimage cont)) ⟨x,hx,inD⟩
  exact ⟨γ,hγ.2,sub hγ.1⟩

variable {W H : Subgroup A} [W.Normal] [H.Normal] [Group.IsPerfect W]
    [Group.IsPerfect H] [IsSimpleGroup (W ⧸ Subgroup.center W)]

theorem rational_move (dense : DenseRange j) (proper : IsProperMap p)
    (op : IsOpenMap p) (onto : Function.Surjective p)
    (central : Centrality p.ker p W) (s : E) (sW : W)
    (nc : sW ∉ Subgroup.center W)
    (conj : ∀ w : W, p s * w.val = (sW*w*sW⁻¹).val * p s)
    {D : Set A} (openD : IsOpen D) (away : (W : Set A) ⊆ D)
    (x : X E p.ker k) (nz : x ≠ 0) :
    ∃ δ : Γ, p (j δ) ∈ D ∧ onX E p.ker k s (onX E p.ker k (j δ) x) ≠
      onX E p.ker k (j δ) x := by
  have : CompactSpace p.ker := isCompact_iff_compactSpace.mp
    (proper.isCompact_preimage isCompact_singleton)
  let ρ := adelic k onto (ker_inner p)
  have compat (w : W) :
      ρ (p s) * (ρ.comp W.subtype) w = (ρ.comp W.subtype) (sW*w*sW⁻¹) * ρ (p s) := by
    change ρ (p s) * ρ w.val = ρ (sW*w*sW⁻¹).val * ρ (p s)
    rw [← map_mul,conj,map_mul]
  obtain ⟨g,ng⟩ := moved (ρ.comp W.subtype) (ρ (p s)) sW nc compat
    (no_local_fixed onto (ker_inner p) central) x nz
  have loc := smooth_adelic onto op (ker_inner p) x
  have adense : DenseRange (p ∘ j) := onto.denseRange.comp dense proper.continuous
  obtain ⟨δ,hδ⟩ := adense.exists_mem_open
    (openD.inter (loc.isOpen_fiber (ρ g.val x))) ⟨g.val,away g.property,rfl⟩
  refine ⟨δ,hδ.1,?_⟩
  change ρ (p s) (ρ g.val x) ≠ ρ g.val x at ng
  have eq : ρ (p (j δ)) x = ρ g.val x := hδ.2
  rw [← eq] at ng
  simpa only [ρ,adelic_apply] using ng

theorem moving_torus (proper : IsProperMap p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (central : Centrality p.ker p H)
    (t : E) (h : H) (proj : p t = h.val)
    (generate : Subgroup.closure (contracted h) = ⊤)
    (x : X E p.ker k) (fix : onX E p.ker k t x = x) : x = 0 := by
  have : CompactSpace p.ker := isCompact_iff_compactSpace.mp
    (proper.isCompact_preimage isCompact_singleton)
  let ρ := adelic k onto (ker_inner p)
  apply torus_fixed (ρ.comp H.subtype) h generate _
    (no_local_fixed onto (ker_inner p) central) x
  · change adelic k onto (ker_inner p) h.val x = x
    rw [← proj,adelic_apply,fix]
  · intro y
    exact (smooth_adelic onto op (ker_inner p) y).comp_continuous continuous_subtype_val

/-- Choose the translate and the neighborhoods before making the
geometric choices. The open conditions O on the approximating rational
element can be imposed after the choice of the exponent. -/
theorem prepare [TotallyDisconnectedSpace E]
    (dense : DenseRange j) (proper : IsProperMap p)
    (op : IsOpenMap p) (onto : Function.Surjective p)
    (centralW : Centrality p.ker p W) (centralH : Centrality p.ker p H)
    (s : E) (sW : W) (nc : sW ∉ Subgroup.center W)
    (conj : ∀ w : W, p s * w.val = (sW*w*sW⁻¹).val * p s)
    (t : E) (h : H) (proj : p t = h.val) (comm : Commute (p t) (p s))
    (generate : Subgroup.closure (contracted h) = ⊤)
    (K : Subgroup A) (cp : IsCompact (K : Set A))
    {D : Set A} (openD : IsOpen D) (away : (W : Set A) ⊆ D)
    (f : V p.ker k) (nz : (invariants E p.ker k).mkQ f ≠ 0) :
    ∃ δ : Γ, p (j δ) ∈ D ∧ ∃ U ∈ 𝓝 (p t), ∃ Z : Set E, ∃ m : ℕ,
      0 < m ∧ Test (onV E p.ker k (j δ) f) K U Z m ∧
      ∀ O : Set A, IsOpen O → (1 : A) ∈ closure O →
        ∃ γ : Γ, p (j γ) ∈ O ∧ ⁅j γ,s⁆ ∈ Z := by
  obtain ⟨δ,inD,moves⟩ := rational_move dense proper op onto centralW s sW nc conj openD away _ nz
  rw [onX_apply (j δ)] at moves
  obtain ⟨c,ne⟩ := witness _ s t comm moves
    (moving_torus proper op onto centralH t h proj generate)
  obtain ⟨U,hU,Z,hZ,m,hm,test⟩ := obtain_test proper K cp _ _ _ ne
  exact ⟨δ,inD,U,hU,Z,m,hm,test,
    fun _ openO near => approximate dense op proper.continuous s c hZ openO near⟩

end ACSP.Detection
