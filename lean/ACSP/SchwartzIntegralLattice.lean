import ACSP.SchwartzSpace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Integral locally constant functions of compact support -/
namespace ACSP.Weil
open scoped Classical TensorProduct
noncomputable section
variable {R k X : Type} [CommRing R] [Field k] [TopologicalSpace X]

def latticeFunctions (k X : Type*) [CommRing k] [TopologicalSpace X] : Submodule k (X → k) where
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

abbrev LatticeTest (k X : Type*) [CommRing k] [TopologicalSpace X] := ↥(latticeFunctions k X)


namespace LatticeTest

def transform (u : R → R) (zero : u 0 = 0) (f : LatticeTest R X) : LatticeTest R X :=
  ⟨u ∘ f.val,f.property.1.comp u,f.property.2.of_isClosed_subset
    (((f.property.1.comp u).isOpen_fiber 0).isClosed_compl)
    (fun x hx h => hx (show u (f.val x) = 0 by rw [h,zero]))⟩

def fiber (f : LatticeTest R X) (a : R) : LatticeTest R X :=
  transform (fun b => if b = 0 then 0 else if a = b then 1 else 0) (by simp) f

theorem expand (f : LatticeTest R X) :
    ∃ s : Finset R, (∀ a ∈ s, ∃ x, f.val x = a) ∧ f = ∑ a ∈ s, a • f.fiber a := by
  let U := Function.support f.val
  have : CompactSpace U := isCompact_iff_compactSpace.mp f.property.2
  have fin := (f.property.1.comp_continuous (continuous_subtype_val (p := fun x => x ∈ U))).range_finite
  refine ⟨fin.toFinset,fun a ha => ?_,?_⟩
  · obtain ⟨x,rfl⟩ := fin.mem_toFinset.mp ha
    exact ⟨x.val,rfl⟩
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  by_cases h : f.val x = 0
  · simp [fiber,transform,h]
  have mem : f.val x ∈ fin.toFinset := fin.mem_toFinset.mpr ⟨⟨x,h⟩,rfl⟩
  simp [fiber,transform,h,mem]

variable [Algebra R k]

def residueMap (R k X : Type) [CommRing R] [Field k] [TopologicalSpace X] [Algebra R k] :
    LatticeTest R X →ₗ[R] Schwartz k X where
  toFun f := ⟨algebraMap R k ∘ f.val,f.property.1.comp _,f.property.2.of_isClosed_subset
    (((f.property.1.comp (algebraMap R k)).isOpen_fiber 0).isClosed_compl)
    (Function.support_comp_subset (map_zero _) _)⟩
  map_add' f g := Subtype.ext (funext fun x => map_add (algebraMap R k) (f.val x) (g.val x))
  map_smul' r f := Subtype.ext (funext fun x => by
    change algebraMap R k (r * f.val x) = r • algebraMap R k (f.val x)
    rw [map_mul,Algebra.smul_def])

theorem residue_onto (sur : Function.Surjective (algebraMap R k)) :
    Function.Surjective (residueMap R k X) := by
  intro f
  let u := Function.surjInv sur
  let v := fun x : k => u x - u 0
  have z : v 0 = 0 := sub_self _
  refine ⟨⟨v ∘ f.val,f.property.1.comp v,f.property.2.of_isClosed_subset
    (((f.property.1.comp v).isOpen_fiber 0).isClosed_compl)
    (Function.support_comp_subset z _)⟩,?_⟩
  apply Subtype.ext
  funext x
  change algebraMap R k (u (f.val x) - u 0) = f.val x
  rw [map_sub,Function.surjInv_eq sur,Function.surjInv_eq sur,sub_zero]

end LatticeTest
end
end ACSP.Weil
