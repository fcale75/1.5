import ACSP.TwoGroupFixed
import ACSP.FirstSpace
import ACSP.LowSubmodule

/-!
# Descending the first simple module to the residue group

It is enough that the successive 2-powers of each element in the
kernel of reduction tend to the identity. This also deals with the
central signs when they are included in the compact group.
-/
namespace ACSP.Balls
open ClassSet Weil Filter Topology
noncomputable section
variable {T K k L : Type} [Group K] [Group L] [Field k] [CharP k 2]
    {σ : K →* (T → k) ≃ₗ[k] (T → k)} {W : Submodule k (T → k)}

theorem SimpleSpace.fixed (H : SimpleSpace σ W) {N : Subgroup K} [nm : N.Normal]
    (fin : ∀ y ∈ W, (Set.range fun g => σ g y).Finite)
    (pow : ∀ g ∈ N, ∀ y ∈ W, ∀ᶠ n : ℕ in atTop, σ (g ^ (2^n : ℕ)) y = y) :
    ∀ g ∈ N, ∀ y ∈ W, σ g y = y := by
  let V : Submodule k (T → k) := {
    carrier := {y | y ∈ W ∧ ∀ g ∈ N, σ g y = y}
    zero_mem' := ⟨W.zero_mem,fun g _ => map_zero _⟩
    add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1,fun g hg => by
      rw [map_add,ha.2 g hg,hb.2 g hg]⟩
    smul_mem' := fun a _ ha => ⟨W.smul_mem a ha.1,fun g hg => by rw [map_smul,ha.2 g hg]⟩ }
  have st : Stable σ V := by
    intro g y hy
    refine ⟨H.stable _ _ hy.1,?_⟩
    intro z hz
    have eq : z*g = g*(g⁻¹*z*g) := by group
    rw [← LinearEquiv.mul_apply,← map_mul,eq,map_mul,LinearEquiv.mul_apply,
      hy.2 _ (nm.conj_mem' z hz g)]
  obtain ⟨x,hx,nx,fix⟩ := fixed_vector (σ := σ.comp N.subtype)
    (fun g => H.stable g.val) H.ne
    (fun y hy => (fin y hy).subset (by rintro _ ⟨g,rfl⟩; exact ⟨g.val,rfl⟩))
    (fun g => pow g.val g.property)
  have ne : V ≠ ⊥ := (Submodule.ne_bot_iff V).mpr
    ⟨x,⟨hx,fun g hg => fix ⟨g,hg⟩⟩,nx⟩
  have eq := H.simple V (fun _ h => h.1) st ne
  intro g hg y hy
  have hv : y ∈ V := eq.symm ▸ hy
  exact hv.2 _ hg

variable [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [TopologicalSpace K] [CompactSpace K] {Δ : Subgroup T} {j : K →* T}

theorem SimpleSpace.residual (H : SimpleSpace (action k j) W) (le : W ≤ functions k Δ)
    (compact : CompactClasses Δ) (cont : Continuous j)
    (p : K →* L) (onto : Function.Surjective p)
    (lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1)) :
    ∃ ρ : L →* W ≃ₗ[k] W, ∀ g : K, ∀ y : W, (ρ (p g) y).val = right k (j g) y.val := by
  have fixed := H.fixed (N := p.ker) (fun y hy => (orbit_lc compact (le hy) cont).range_finite)
    (by
      intro g hg y hy
      have h := (lim g hg).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (orbit_lc compact (le hy) cont) 1)
      simpa using h)
  let μ := Shear.restrict (action k j) W H.stable
  have incl : p.ker ≤ μ.ker := by
    intro g hg
    exact MonoidHom.mem_ker.mpr (LinearEquiv.ext fun y => Subtype.ext (fixed g hg y y.property))
  let ρ := p.liftOfSurjective onto ⟨μ,incl⟩
  have eq : ρ.comp p = μ := congrArg Subtype.val
    ((p.liftOfSurjective (G₃ := W ≃ₗ[k] W) onto).symm_apply_apply ⟨μ,incl⟩)
  refine ⟨ρ,fun g y => ?_⟩
  rw [← MonoidHom.comp_apply,eq]
  rfl

end
end ACSP.Balls
