import ACSP.FiniteChoice
import ACSP.Generation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Relations of a ball

A function satisfies the relations of a vector if every linear
relation among its translates also holds among the corresponding
right translates of the function. For a cyclic vector this is
equivalent to being its image under an intertwining map.
-/
namespace ACSP.Balls
open Generation
noncomputable section
variable {G T k Y : Type} [Group G] [Group T] [Field k] [AddCommGroup Y] [Module k Y]

def relations (i : G →* T) (ω : G →* Y ≃ₗ[k] Y) (y : Y) : Submodule k (T → k) where
  carrier := {b | ∀ (s : Finset G) (a : G → k), (∑ g ∈ s, a g • ω g y) = 0 →
    ∀ t, (∑ g ∈ s, a g * b (t*i g)) = 0}
  zero_mem' := by intro s a _ t; simp
  add_mem' := by
    intro b c hb hc s a h t
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hb s a h t,hc s a h t,add_zero]
  smul_mem' := by
    intro r b hb s a h t
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ r,← Finset.mul_sum,hb s a h t,mul_zero]

variable {i : G →* T} {ω : G →* Y ≃ₗ[k] Y} {y : Y} {b : T → k}

theorem of_map (f : Y →ₗ[k] T → k) (eq : ∀ g z t, f (ω g z) t = f z (t*i g)) :
    f y ∈ relations i ω y := by
  intro s a h t
  have e := congrArg (fun z => f z t) h
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq,map_zero,
    Pi.zero_apply] using e

theorem map_of_cyclic (gen : Cyclic ω y) (h : b ∈ relations i ω y) :
    ∃ f : Y →ₗ[k] T → k, f y = b ∧ ∀ g z t, f (ω g z) t = f z (t*i g) := by
  let p := Finsupp.linearCombination k (fun g => ω g y)
  let q := Finsupp.linearCombination k (fun g t => b (t * i g))
  have surj : p.range = ⊤ := (Finsupp.range_linearCombination k).trans gen
  obtain ⟨s,sec⟩ := p.exists_rightInverse_of_surjective surj
  have kill (a : G →₀ k) (zero : p a = 0) : q a = 0 := by
    simp only [p,Finsupp.linearCombination_apply,Finsupp.sum] at zero
    funext t
    simpa only [q,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply] using h a.support a zero t
  let f := q.comp s
  have comp (a : G →₀ k) : f (p a) = q a := by
    have e : p (s (p a)) = p a := DFunLike.congr_fun sec _
    have r := kill (s (p a) - a) (by rw [map_sub,e,sub_self])
    rw [map_sub] at r
    exact sub_eq_zero.mp r
  have on (g : G) : f (ω g y) = fun t => b (t * i g) := by
    simpa only [p,q,Finsupp.linearCombination_single,one_smul] using comp (Finsupp.single g 1)
  refine ⟨f,by simpa using on 1,?_⟩
  intro g
  let r := LinearMap.funLeft k k (fun t => t * i g)
  have e : f.comp (ω g).toLinearMap = r.comp f := by
    apply LinearMap.ext_on_range gen
    intro l
    change f (ω g (ω l y)) = r (f (ω l y))
    rw [← LinearEquiv.mul_apply,← map_mul,on,on]
    funext t
    exact congrArg b (by simp [mul_assoc])
  intro z t
  exact congrFun (DFunLike.congr_fun e z) t

theorem relations_iff (gen : Cyclic ω y) :
    b ∈ relations i ω y ↔
      ∃ f : Y →ₗ[k] T → k, f y = b ∧ ∀ g z t, f (ω g z) t = f z (t*i g) := by
  refine ⟨map_of_cyclic gen,?_⟩
  rintro ⟨f,rfl,eq⟩
  exact of_map f eq

theorem frobenius_relations {X : Type} (ev : Y →ₗ[k] X → k) (inj : Function.Injective ev)
    (σ : k ≃+* k) (d : X → X) (compat : ∀ g x, σ (ev (ω g y) x) = ev (ω g y) (d x))
    (h : b ∈ relations i ω y) : σ ∘ b ∈ relations i ω y := by
  intro s a zero t
  have rel : (∑ g ∈ s, σ.symm (a g) • ω g y) = 0 := by
    apply inj
    funext x
    apply σ.injective
    have vanish := congrArg (fun z => ev z (d x)) zero
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,
      Pi.zero_apply] at vanish
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,
      Pi.zero_apply,map_mul,RingEquiv.apply_symm_apply,compat,vanish]
  have e := congrArg σ (h s (σ.symm ∘ a) rel t)
  simpa only [Function.comp_apply,map_sum,map_mul,RingEquiv.apply_symm_apply,map_zero] using e

end
end ACSP.Balls
