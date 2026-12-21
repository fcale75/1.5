import ACSP.Inducing

/-!
# An explicit injection into an unnormalized principal series

An inducing functional l gives the functions fᵥ(g) = l(gv).
We keep the point of the compact subgroup at which the function
for the chosen vector does not vanish, for reading off the inducing
characters at principal level.
-/
namespace ACSP.Picard
open Weil Generation Frequency

variable {k V G T : Type*} [Field k] [Group G] [CommGroup T] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (U : Subgroup G) (τ : T →* G)

theorem cyclic_full (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    {x : V} (nx : x ≠ 0) : cyclic ρ x = ⊤ := by
  apply irr _ (orbit_stable ρ x)
  exact (Submodule.ne_bot_iff _).mpr ⟨x,(generator ρ x).property,nx⟩

def functions (l : V →ₗ[k] k) : V →ₗ[k] G → k :=
  LinearMap.pi (fun g => l.comp (ρ g).toLinearMap)

theorem functions_apply (l : V →ₗ[k] k) (v : V) (g : G) :
    functions ρ l v g = l (ρ g v) := rfl

theorem functions_equivariant (l : V →ₗ[k] k) (v : V) (g h : G) :
    functions ρ l (ρ g v) h = functions ρ l v (h*g) := by
  rw [functions_apply,functions_apply,map_mul,LinearEquiv.mul_apply]

theorem functions_injective (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    (l : V →ₗ[k] k) (x : V) (h : G) (ne : l (ρ h x) ≠ 0) :
    Function.Injective (functions ρ l) := by
  apply LinearMap.ker_eq_bot.mp
  by_contra bad
  have stable : Stable ρ (functions ρ l).ker := by
    intro g v hv
    apply LinearMap.mem_ker.mpr
    funext b
    rw [functions_equivariant,LinearMap.mem_ker.mp hv]
    rfl
  have mem : x ∈ (functions ρ l).ker := by rw [irr _ stable bad]; trivial
  exact ne (congrFun (LinearMap.mem_ker.mp mem) h)

variable [TopologicalSpace G] [TopologicalSpace T]

structure Induced (K : Set G) (x : V) where
  χ : T →* kˣ
  lc : IsLocallyConstant χ
  f : V →ₗ[k] G → k
  inj : Function.Injective f
  smooth : ∀ v, IsLocallyConstant (f v)
  equiv : ∀ v a g, f (ρ a v) g = f v (g*a)
  unip : ∀ u ∈ U, ∀ v g, f v (u*g) = f v g
  torus : ∀ t v g, f v (τ t*g) = (χ t : k) * f v g
  witness : ∃ h ∈ K, f x h ≠ 0

theorem principal_series [IsAlgClosed k]
    (norm : ∀ t u, u ∈ U → τ t * u * (τ t)⁻¹ ∈ U)
    (ct : Continuous τ) {S : Set T} (cs : IsCompact S) (gen : Submonoid.closure S = ⊤)
    {K : Set G} (cp : IsCompact K) (iw : Iwasawa U τ K)
    (sm : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    (x : V) (nx : x ≠ 0) (survives : Occurs (ρ.comp U.subtype) 1 x) :
    Nonempty (Induced ρ U τ K x) := by
  obtain ⟨χ,l,⟨h,hh,ne⟩,hu,ht⟩ :=
    inducing ρ U τ norm ct cs gen cp iw sm x (cyclic_full ρ irr nx) survives
  have lc : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((sm (ρ h x)).comp_continuous ct) a] with b eq
    apply Units.ext
    apply mul_right_cancel₀ ne
    rw [← ht,← ht]
    exact congrArg l eq
  refine ⟨⟨χ,lc,functions ρ l,functions_injective ρ irr l x h ne,
    fun v => (sm v).comp l,functions_equivariant ρ l,?_,?_,h,hh,ne⟩⟩
  · intro u mem v g
    rw [functions_apply,functions_apply,map_mul,LinearEquiv.mul_apply,hu _ mem]
  · intro t v g
    rw [functions_apply,functions_apply,map_mul,LinearEquiv.mul_apply,ht]

end ACSP.Picard
