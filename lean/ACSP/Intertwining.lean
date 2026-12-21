import ACSP.MinimalCover

/-!
# Comparing actions using all Heisenberg intertwiners

Let α act on the original representation and ω on a two-variable
Schrödinger model. Consider all linear maps respecting a collection
of operators on these two spaces. The operators may be a generating
set of Heisenberg elements closed under simultaneous conjugation.

If every such map intertwines a set of lifted shears, it intertwines
the whole cover. No smoothness of an infinite dimensional Hom space
is required, since equality is tested separately on each vector.
-/
namespace ACSP.Intertwining
open Cover

variable {E L Q V Y k : Type*} [Group E] [Group L] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    (α : E →* V ≃ₗ[k] V) (ω : E →* Y ≃ₗ[k] Y)
    (a : Q → V ≃ₗ[k] V) (b : Q → Y ≃ₗ[k] Y)

def Respects (f : V →ₗ[k] Y) : Prop := ∀ q x, f (a q x) = b q (f x)

def Covariant : Prop := ∀ g q, ∃ r,
  α g * a q = a r * α g ∧ ω g * b q = b r * ω g

def agree : Subgroup E where
  carrier := {g | ∀ f : V →ₗ[k] Y, Respects a b f → ∀ x, f (α g x) = ω g (f x)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh f hf x
    rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,hg f hf,hh f hf]
  inv_mem' := by
    intro g hg f hf x
    apply (ω g).injective
    rw [← hg f hf,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,
      ← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,map_one]
    rfl

theorem normal (cov : Covariant α ω a b) : (agree α ω a b).Normal := by
  constructor
  intro h hh g f hf x
  let u := ((ω g⁻¹).toLinearMap.comp f).comp (α g).toLinearMap
  have hu : Respects a b u := by
    intro q v
    obtain ⟨r,ea,eb⟩ := cov g q
    change ω g⁻¹ (f (α g (a q v))) = b q (ω g⁻¹ (f (α g v)))
    rw [← LinearEquiv.mul_apply,ea,LinearEquiv.mul_apply,hf]
    apply (ω g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,
      ← LinearEquiv.mul_apply (ω g),eb,LinearEquiv.mul_apply,← LinearEquiv.mul_apply (ω g),
      ← map_mul,mul_inv_cancel,map_one]
    rfl
  have e := hh u hu (α g⁻¹ x)
  change ω g⁻¹ (f (α g (α h (α g⁻¹ x)))) = ω h (ω g⁻¹ (f (α g (α g⁻¹ x)))) at e
  rw [← LinearEquiv.mul_apply (α g) (α g⁻¹),← map_mul,mul_inv_cancel,map_one] at e
  apply (ω g⁻¹).injective
  simp only [map_mul,LinearEquiv.mul_apply] 
  rw [← LinearEquiv.mul_apply (ω g⁻¹) (ω g),← map_mul,inv_mul_cancel,map_one]
  exact e

variable [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace L]
    {p : E →* L} {σ : E}

theorem all (cover : Cover.Minimal p σ)
    (sa : ∀ x, IsLocallyConstant (fun g => α g x))
    (sb : ∀ y, IsLocallyConstant (fun g => ω g y))
    (cov : Covariant α ω a b) (S : Set E)
    (gen : Subgroup.normalClosure (p '' S) = ⊤)
    (upper : ∀ g ∈ S, ∀ f : V →ₗ[k] Y, Respects a b f → ∀ x, f (α g x) = ω g (f x)) :
    ∀ g, ∀ f : V →ₗ[k] Y, Respects a b f → ∀ x, f (α g x) = ω g (f x) := by
  let J := agree α ω a b
  have cl : IsClosed (J : Set E) := by
    have eq : (J : Set E) =
        ⋂ f : {f : V →ₗ[k] Y // Respects a b f}, ⋂ x : V, {g | f.val (α g x) - ω g (f.val x) = 0} := by
      ext g
      simp only [Set.mem_iInter,Set.mem_ofPred_eq,sub_eq_zero]
      exact ⟨fun h f => h f.val f.property,fun h f hf => h ⟨f,hf⟩⟩
    rw [eq]
    exact isClosed_iInter (fun f => isClosed_iInter (fun x =>
      (((sa x).comp f.val).sub (sb (f.val x))).isClosed_fiber 0))
  have : (J.map p).Normal := (normal α ω a b cov).map p cover.onto
  have full : J.map p = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,upper g hg,rfl⟩
  have full' := cover.full J cl (fun l => Subgroup.mem_map.mp
    (show l ∈ J.map p by rw [full]; trivial))
  exact fun g => show g ∈ J by rw [full']; trivial

end ACSP.Intertwining

