import ACSP.TranslationDifference

/-!
# Linear relations for translates of products

A map defined on the span of the translates can be extended linearly
to all functions. No continuity of the extension is required. Two
such maps give the pointwise product on functions of two variables
by applying them successively and evaluating both at the same point.
-/
namespace ACSP.Balls
open ClassSet
noncomputable section
variable {T G X Y V k : Type} [Group T] [Group G] [Field k]
    [AddCommGroup V] [Module k V] {i : G →* T} {b c : T → k}

def Coeff (i : G →* T) (R : G → X → k) (b : T → k) : Prop :=
  ∃ L : (X → k) →ₗ[k] T → k, ∀ g t, L (R g) t = b (t*i g)

theorem coefficients {ω : G →* V ≃ₗ[k] V} {v : V} (h : b ∈ relations i ω v)
    (ev : V →ₗ[k] X → k) (inj : Function.Injective ev) :
    Coeff i (fun g => ev (ω g v)) b := by
  let p := Finsupp.linearCombination k (fun g => ev (ω g v))
  let q := Finsupp.linearCombination k (fun g t => b (t * i g))
  have kill (a : G →₀ k) (zero : p a = 0) : q a = 0 := by
    have aux : ∑ g ∈ a.support, a g • ω g v = 0 := by
      apply inj
      rw [map_zero,map_sum]
      simp only [map_smul]
      exact zero
    funext t
    simpa only [q,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply] using h a.support a aux t
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,a,rfl⟩; exact ⟨a,rfl⟩))
  obtain ⟨L,hL⟩ := (q.comp s).exists_extend
  have map (a : G →₀ k) : L (p a) = q a := by
    have e : p (s (p.rangeRestrict a)) = p a :=
      congrArg Subtype.val (DFunLike.congr_fun hs (p.rangeRestrict a))
    have r := kill (s (p.rangeRestrict a) - a) (by rw [map_sub,e,sub_self])
    rw [map_sub] at r
    exact (DFunLike.congr_fun hL (p.rangeRestrict a)).trans (sub_eq_zero.mp r)
  refine ⟨L,fun g t => ?_⟩
  simpa [p,q] using congrFun (map (Finsupp.single g 1)) t

variable {R : G → X → k} {S : G → Y → k}

theorem Coeff.multiply (hb : Coeff i R b) (hc : Coeff i S c) :
    Coeff i (fun g (z : X × Y) => R g z.1 * S g z.2) (b*c) := by
  obtain ⟨L,hl⟩ := hb
  obtain ⟨M,hm⟩ := hc
  let N : (X × Y → k) →ₗ[k] T → k := {
    toFun f t := L (fun x => M (fun y => f (x,y)) t) t
    map_add' := by
      intro f g
      funext t
      simp only [Pi.add_apply]
      change L (fun x => M ((fun y => f (x,y)) + (fun y => g (x,y))) t) t = _
      simp only [map_add,Pi.add_apply]
      exact congrFun (map_add L _ _) t
    map_smul' := by
      intro a f
      funext t
      change L (fun x => M (a • (fun y => f (x,y))) t) t = a • _
      simp only [map_smul,Pi.smul_apply]
      exact congrFun (map_smul L a _) t }
  refine ⟨N,fun g t => ?_⟩
  have e (x : X) : M (fun y => R g x * S g y) t = c (t*i g) * R g x := by
    change M (R g x • S g) t = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,hm,mul_comm]
  change L (fun x => M (fun y => R g x * S g y) t) t = b (t*i g) * c (t*i g)
  simp_rw [e]
  change L (c (t*i g) • R g) t = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,hl,mul_comm]

end
end ACSP.Balls
