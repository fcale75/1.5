import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Ordinary singular cohomology in degree one

The edges of the standard triangle run from 0 to 1, from 1 to 2
and from 0 to 2. Use arbitrary functions on singular simplices.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section

def triangle : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

theorem convex : Convex ℝ triangle := by
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  exact (convex_halfSpace_ge f.isLinear 0).inter ((convex_halfSpace_ge g.isLinear 0).inter
    (convex_halfSpace_le (f+g).isLinear 1))

def v₀ : triangle := ⟨(0,0),by simp [triangle]⟩
def v₁ : triangle := ⟨(1,0),by simp [triangle]⟩
def v₂ : triangle := ⟨(0,1),by simp [triangle]⟩

instance : ContractibleSpace triangle := convex.contractibleSpace ⟨_,v₀.property⟩
instance : LocallyPathConnectedSpace triangle := Convex.locallyPathConnectedSpace _ convex

def e₀₁ : C(I,triangle) :=
  ⟨fun s => ⟨(s.val,0),s.property.1,le_rfl,by simpa using s.property.2⟩,by fun_prop⟩
def e₀₂ : C(I,triangle) :=
  ⟨fun s => ⟨(0,s.val),le_rfl,s.property.1,by simpa using s.property.2⟩,by fun_prop⟩
def e₁₂ : C(I,triangle) :=
  ⟨fun s => ⟨(1-s.val,s.val),sub_nonneg.mpr s.property.2,s.property.1,by simp⟩,by fun_prop⟩

theorem e₁₂_zero : e₁₂ 0 = v₁ := by apply Subtype.ext; simp [e₁₂,v₁]
theorem e₁₂_one : e₁₂ 1 = v₂ := by apply Subtype.ext; simp [e₁₂,v₂]

variable (Y k : Type) [TopologicalSpace Y] [Field k]

def cocycles : Submodule k (C(I,Y) → k) where
  carrier := {w | ∀ s : C(triangle,Y), w (s.comp e₀₁) + w (s.comp e₁₂) = w (s.comp e₀₂)}
  zero_mem' := fun _ => zero_add _
  add_mem' := by
    intro u v hu hv s
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,add_add_add_comm,hu,hv]
  smul_mem' := by
    intro r u hu s
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,← smul_add,hu]

def boundary : (Y → k) →ₗ[k] cocycles Y k where
  toFun f := ⟨fun p => f (p 1) - f (p 0),by
    intro s
    change f (s v₁) - f (s v₀) + (f (s (e₁₂ 1)) - f (s (e₁₂ 0))) = f (s v₂) - f (s v₀)
    rw [e₁₂_zero,e₁₂_one]
    abel⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    exact add_sub_add_comm _ _ _ _
  map_smul' r f := by
    apply Subtype.ext
    funext p
    exact (smul_sub r (f (p 1)) (f (p 0))).symm

abbrev H1 := (cocycles Y k) ⧸ (boundary Y k).range

end
end ACSP.Picard.Singular
