import ACSP.Axis
import Mathlib.Topology.Homeomorph.Defs

/-!
# Locally constant compactly supported functions

Multiplication by a locally constant unit and a change of variables
give a linear automorphism, also in positive characteristic.
-/
namespace ACSP.Weil
noncomputable section
variable {k X Y : Type*} [Field k] [TopologicalSpace X] [TopologicalSpace Y]

def testFunctions (k X : Type*) [Field k] [TopologicalSpace X] : Submodule k (X → k) where
  carrier := {f | IsLocallyConstant f ∧ IsCompact (Function.support f)}
  zero_mem' := ⟨IsLocallyConstant.const 0,by simp⟩
  add_mem' := by
    rintro f g ⟨a,b⟩ ⟨c,d⟩
    exact ⟨a.add c,(b.union d).of_isClosed_subset ((a.add c).isOpen_fiber 0).isClosed_compl
      (Function.support_add f g)⟩
  smul_mem' := by
    rintro r f ⟨a,b⟩
    have l : IsLocallyConstant (r • f) := a.comp (fun x => r • x)
    refine ⟨l,b.of_isClosed_subset (l.isOpen_fiber 0).isClosed_compl ?_⟩
    intro x hx zero
    exact hx (by rw [Pi.smul_apply,zero,smul_zero])

abbrev Schwartz (k X : Type*) [Field k] [TopologicalSpace X] := ↥(testFunctions k X)

namespace Schwartz
def evaluate (e : X ≃ₜ Y) : Schwartz k Y →ₗ[k] X → k where
  toFun f := f.val ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective (e : X ≃ₜ Y) : Function.Injective (evaluate (k := k) e) := by
  intro f g h
  apply Subtype.ext
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact congrFun h x

theorem onto (e : X ≃ₜ Y) (f : X → k) (lc : IsLocallyConstant f)
    (cp : IsCompact (Function.support f)) : f ∈ (evaluate e).range := by
  refine ⟨⟨f ∘ e.symm,lc.comp_continuous e.symm.continuous,e.symm.isCompact_preimage.mpr cp⟩,?_⟩
  funext x
  exact congrArg f (e.symm_apply_apply x)

def weighted (e : X ≃ₜ X) (m : X → kˣ) (lc : IsLocallyConstant m) :
    Schwartz k X →ₗ[k] Schwartz k X where
  toFun f := by
    let F := fun x => (m x : k) * f.val (e x)
    have a : IsLocallyConstant F := (lc.comp Units.val).mul (f.property.1.comp_continuous e.continuous)
    refine ⟨F,a,(e.isCompact_preimage.mpr f.property.2).of_isClosed_subset
      (a.isOpen_fiber 0).isClosed_compl ?_⟩
    intro x hx h
    apply hx
    change f.val (e x) = 0 at h
    simp [F,h]
  map_add' f g := Subtype.ext (funext fun x => mul_add (m x : k) (f.val (e x)) (g.val (e x)))
  map_smul' r f := Subtype.ext (funext fun x => mul_left_comm (m x : k) r (f.val (e x)))

def operator (e : X ≃ₜ X) (m : X → kˣ) (lc : IsLocallyConstant m) : Schwartz k X ≃ₗ[k] Schwartz k X :=
  LinearEquiv.ofLinearMap (weighted e m lc)
    (weighted e.symm (fun x => (m (e.symm x))⁻¹)
      ((lc.comp_continuous e.symm.continuous).comp Inv.inv))
    (by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change (m x : k) * ((↑((m (e.symm (e x)))⁻¹) : k) * f.val (e.symm (e x))) = f.val x
      rw [e.symm_apply_apply,← mul_assoc,Units.mul_inv,one_mul])
    (by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change (↑((m (e.symm x))⁻¹) : k) * ((m (e.symm x) : k) * f.val (e (e.symm x))) = f.val x
      rw [e.apply_symm_apply,← mul_assoc,Units.inv_mul,one_mul])

end Schwartz
end
end ACSP.Weil
