import ACSP.SchwartzSpace
import ACSP.LocalOperator

/-!
# Restriction of operators to the line where the two other variables vanish

Commuting with enough multipliers implies that the two slices
at z and −z determine the output there. At z = 0 this gives an
actual action on functions of one variable.
-/
namespace ACSP.Axis
open Weil Projection Topology Filter
noncomputable section
variable {P Z k G : Type*} [Field k] [Group G]
    [Field P] [TopologicalSpace P] [AddCommGroup Z] [TopologicalSpace Z]

def sectionAt (h : Schwartz k Z) : EvenSpace k P →ₗ[k] Schwartz k (P × Z) where
  toFun f := by
    have lc : IsLocallyConstant (fun x : P × Z => f.val x.1 * h.val x.2) :=
      (f.property.1.comp_continuous continuous_fst).mul (h.property.1.comp_continuous continuous_snd)
    exact ⟨_,lc,(f.property.2.1.prod h.property.2).of_isClosed_subset
      (lc.isOpen_fiber 0).isClosed_compl (fun _ hx =>
        ⟨left_ne_zero_of_mul hx,right_ne_zero_of_mul hx⟩)⟩
  map_add' f g := Subtype.ext (funext fun x => add_mul (f.val x.1) (g.val x.1) (h.val x.2))
  map_smul' r f := Subtype.ext (funext fun x => mul_assoc r (f.val x.1) (h.val x.2))

omit [AddCommGroup Z] in
theorem section_apply (h : Schwartz k Z) (y : EvenSpace k P) (t : P) (z : Z) :
    (sectionAt h y).val (t,z) = y.val t * h.val z := rfl

variable (ρ : G →* Schwartz k (P × Z) ≃ₗ[k] Schwartz k (P × Z))

structure OnLine (ρ : G →* Schwartz k (P × Z) ≃ₗ[k] Schwartz k (P × Z)) : Prop where
  distinguish : ∀ g t z u w, z ≠ w → z ≠ -w →
    Distinguishes (testFunctions k (P × Z)).subtype (ρ g).toLinearMap (t,z) (u,w)
  even : ∀ g f, (∀ t z, f.val (-t,z) = f.val (t,z)) →
    ∀ t z, (ρ g f).val (-t,z) = (ρ g f).val (t,z)

namespace OnLine
variable {ρ} (A : OnLine ρ)
include A

theorem compare (g : G) (f h : Schwartz k (P × Z)) (z : Z)
    (same : ∀ t, f.val (t,z) = h.val (t,z)) (opp : ∀ t, f.val (t,-z) = h.val (t,-z)) (t : P) :
    (ρ g f).val (t,z) = (ρ g h).val (t,z) := by
  have eq : (ρ g (f-h)).val (t,z) = 0 := by
    apply local_zero (testFunctions k (P × Z)).subtype (ρ g).toLinearMap
      Subtype.val_injective (t,z) (f-h) (f-h).property.2
    rintro ⟨u,w⟩ hw
    change f.val (u,w) - h.val (u,w) ≠ 0 at hw
    apply A.distinguish
    · rintro rfl
      exact hw (sub_eq_zero.mpr (same u))
    intro e
    rw [show w = -z by rw [e,neg_neg]] at hw
    exact hw (sub_eq_zero.mpr (opp u))
  rw [map_sub] at eq
  exact sub_eq_zero.mp eq

variable {h : Schwartz k Z}

def onZero (A : OnLine ρ) (h : Schwartz k Z) (g : G) : EvenSpace k P →ₗ[k] EvenSpace k P where
  toFun y := by
    let f := ρ g (sectionAt h y)
    have ev := A.even g (sectionAt h y)
      (fun t z => by rw [section_apply,section_apply,y.property.2.2.1])
    have lc : IsLocallyConstant (fun t => f.val (t,0)) :=
      f.property.1.comp_continuous (continuous_id.prodMk continuous_const)
    refine ⟨_,lc,(f.property.2.image continuous_fst).of_isClosed_subset
      (lc.isOpen_fiber 0).isClosed_compl ?_,fun t => ev t 0,by simp⟩
    exact fun t ht => ⟨(t,0),ht,rfl⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    change (ρ g (sectionAt h (x+y))).val (t,0) = _
    rw [map_add,map_add]; rfl
  map_smul' r y := by
    apply Subtype.ext
    funext t
    change (ρ g (sectionAt h (r • y))).val (t,0) = _
    rw [map_smul,map_smul]; rfl

theorem onZero_apply (one : h.val 0 = 1) (g : G) (f : Schwartz k (P × Z)) (y : EvenSpace k P)
    (e : ∀ t, f.val (t,0) = y.val t) (t : P) :
    (ρ g f).val (t,0) = (A.onZero h g y).val t := by
  have same (s) : f.val (s,0) = (sectionAt h y).val (s,0) := by
    rw [section_apply,one,mul_one,e]
  exact A.compare g f _ 0 same (by rw [neg_zero]; exact same) t

theorem onZero_mul (one : h.val 0 = 1) (g l : G) :
    (A.onZero h g).comp (A.onZero h l) = A.onZero h (g*l) := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext t
  change _ = (ρ (g*l) (sectionAt h y)).val (t,0)
  rw [map_mul,LinearEquiv.mul_apply]
  exact (A.onZero_apply one g _ _ (fun _ => rfl) t).symm

theorem onZero_one (one : h.val 0 = 1) : A.onZero h 1 = LinearMap.id := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext t
  change (ρ 1 (sectionAt h y)).val (t,0) = y.val t
  rw [map_one]
  change (sectionAt h y).val (t,0) = y.val t
  rw [section_apply,one,mul_one]

def action (A : OnLine ρ) (one : h.val 0 = 1) : G →* EvenSpace k P ≃ₗ[k] EvenSpace k P where
  toFun g := LinearEquiv.ofLinearMap (A.onZero h g) (A.onZero h g⁻¹)
    (by rw [A.onZero_mul one,mul_inv_cancel,A.onZero_one one])
    (by rw [A.onZero_mul one,inv_mul_cancel,A.onZero_one one])
  map_one' := LinearEquiv.toLinearMap_injective (A.onZero_one one)
  map_mul' g l := LinearEquiv.toLinearMap_injective (A.onZero_mul one g l).symm

end OnLine
end
end ACSP.Axis
