import ACSP.Intertwining
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Descent along a Heisenberg intertwiner

Suppose that every element of G can be implemented on Y separately.
The common stabilizer of the kernels of all intertwiners V → Y is
then normal in G. Once a normally generating set preserves the
kernels, each surjective intertwiner gives an actual action on Y.
-/
namespace ACSP.Intertwining
noncomputable section
variable {G Q V Y k : Type*} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    (α : G →* V ≃ₗ[k] V) (a : Q → V ≃ₗ[k] V) (b : Q → Y ≃ₗ[k] Y)

def kernels : Subgroup G where
  carrier := {g | ∀ f : V →ₗ[k] Y, Respects a b f → ∀ x, f (α g x) = 0 ↔ f x = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh f hf x
    rw [map_mul,LinearEquiv.mul_apply,hg f hf,hh f hf]
  inv_mem' := by
    intro g hg f hf x
    have e := hg f hf (α g⁻¹ x)
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at e
    exact e.symm

theorem normal_kernels
    (cov : ∀ g, ∃ T : Y ≃ₗ[k] Y, ∀ q, ∃ r, α g * a q = a r * α g ∧ T * b q = b r * T) :
    (kernels α a b).Normal := by
  constructor
  intro h hh g f hf x
  obtain ⟨T,hT⟩ := cov g
  let u := (T.symm.toLinearMap.comp f).comp (α g).toLinearMap
  have hu : Respects a b u := by
    intro q v
    obtain ⟨r,ea,eb⟩ := hT q
    change T.symm (f (α g (a q v))) = b q (T.symm (f (α g v)))
    rw [← LinearEquiv.mul_apply,ea,LinearEquiv.mul_apply,hf]
    apply T.injective
    rw [LinearEquiv.apply_symm_apply,← LinearEquiv.mul_apply T,eb,LinearEquiv.mul_apply,
      LinearEquiv.apply_symm_apply]
  have e := hh u hu (α g⁻¹ x)
  change T.symm (f (α g (α h (α g⁻¹ x)))) = 0 ↔ T.symm (f (α g (α g⁻¹ x))) = 0 at e
  rw [T.symm.map_eq_zero_iff,T.symm.map_eq_zero_iff,← LinearEquiv.mul_apply (α g) (α g⁻¹),
    ← map_mul,mul_inv_cancel,map_one] at e
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply]
  exact e

theorem descend {f : V →ₗ[k] Y} (sur : Function.Surjective f)
    (stable : ∀ g x, f (α g x) = 0 ↔ f x = 0) :
    ∃ ω : G →* Y ≃ₗ[k] Y, ∀ g x, f (α g x) = ω g (f x) := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let T := fun g => (f.comp (α g).toLinearMap).comp s
  have eq (g) (x) : f (α g x) = T g (f x) := by
    change f (α g x) = f (α g (s (f x)))
    rw [← sub_eq_zero,← map_sub,← map_sub,stable,map_sub,← LinearMap.comp_apply,hs,
      LinearMap.id_apply,sub_self]
  have one : T 1 = LinearMap.id := by
    ext y
    obtain ⟨x,rfl⟩ := sur y
    rw [← eq,map_one]
    rfl
  have mul (g h : G) : T (g*h) = (T g).comp (T h) := by
    ext y
    obtain ⟨x,rfl⟩ := sur y
    change T (g*h) (f x) = T g (T h (f x))
    rw [← eq,← eq,← eq,map_mul,LinearEquiv.mul_apply]
  have inv (g : G) : (T g).comp (T g⁻¹) = LinearMap.id := by rw [← mul,mul_inv_cancel,one]
  let ω : G →* Y ≃ₗ[k] Y := {
    toFun := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹) (inv g) (by rw [← mul,inv_mul_cancel,one])
    map_one' := LinearEquiv.ext (fun y => LinearMap.congr_fun one y)
    map_mul' := fun g h => LinearEquiv.ext (fun y => LinearMap.congr_fun (mul g h) y) }
  exact ⟨ω,eq⟩

theorem quotient_action
    (cov : ∀ g, ∃ T : Y ≃ₗ[k] Y, ∀ q, ∃ r, α g * a q = a r * α g ∧ T * b q = b r * T)
    {S : Set G} (gen : Subgroup.normalClosure S = ⊤)
    (upper : ∀ g ∈ S, ∀ f : V →ₗ[k] Y, Respects a b f → ∀ x, f (α g x) = 0 ↔ f x = 0)
    {f : V →ₗ[k] Y} (hf : Respects a b f) (sur : Function.Surjective f) :
    ∃ ω : G →* Y ≃ₗ[k] Y, ∀ g x, f (α g x) = ω g (f x) := by
  have := normal_kernels α a b cov
  have full : kernels α a b = ⊤ := by
    apply top_unique
    rw [← gen]
    exact Subgroup.normalClosure_le_normal (fun g hg => upper g hg)
  apply descend α sur
  intro g
  have hg : g ∈ kernels α a b := by rw [full]; trivial
  exact hg f hf

end
end ACSP.Intertwining
