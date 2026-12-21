import ACSP.SliceSections
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Recovering a tensor of sections from its values

Apply the coordinate functionals of a basis of the second factor.
Each coordinate is a section and is determined by all its values. -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
open TensorProduct Module
variable {k X : Type} [Field k] [AddCommGroup X] (R : LocalFunctions k X)
    (F : Frame k X) (W : Type) [AddCommGroup W] [Module k W]

def tensorValues : R.sections F ⊗[k] W →ₗ[k] (X → W) :=
  TensorProduct.lift {
    toFun := fun s => {
      toFun := fun w x => s.val x • w
      map_add' := fun w u => funext (fun x => smul_add (s.val x) w u)
      map_smul' := fun a w => funext (fun x => smul_comm (s.val x) a w) }
    map_add' := fun s t => LinearMap.ext (fun w => funext (fun x => add_smul (s.val x) (t.val x) w))
    map_smul' := fun a s => LinearMap.ext (fun w => funext (fun x => mul_smul a (s.val x) w)) }

theorem tensorValues_tmul (s : R.sections F) (w : W) (x : X) :
    R.tensorValues F W (s ⊗ₜ[k] w) x = s.val x • w := rfl

theorem tensorValues_coord {ι : Type} [DecidableEq ι] (b : Basis ι k W)
    (t : R.sections F ⊗[k] W) (i : ι) (x : X) :
    ((TensorProduct.equivFinsuppOfBasisRight b t) i).val x =
      b.repr (R.tensorValues F W t x) i := by
  induction t using TensorProduct.inductionOn with
  | tmul s w =>
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,tensorValues_tmul,
      map_smul,Finsupp.smul_apply]
    exact mul_comm _ _
  | add a b ha hb =>
    simp only [map_add,Finsupp.add_apply,Submodule.coe_add,Pi.add_apply,ha,hb]

theorem tensorValues_injective : Function.Injective (R.tensorValues F W) := by
  classical
  let b := Module.Free.chooseBasis k W
  intro u v h
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  refine Subtype.ext (funext fun x => ?_)
  rw [tensorValues_coord,tensorValues_coord,h]

variable {W}

def tensorRestrictions (U : Submodule k W) :
    R.sections F ⊗[k] U →ₗ[k] (X → W) where
  toFun v x := (R.tensorValues F U v x).val
  map_add' a b := by funext x; rw [map_add,Pi.add_apply]; rfl
  map_smul' a v := by funext x; rw [map_smul,Pi.smul_apply]; rfl

theorem tensorRestrictions_tmul (U : Submodule k W) (s : R.sections F) (w : U) (x : X) :
    R.tensorRestrictions F U (s ⊗ₜ[k] w) x = s.val x • w.val := rfl

theorem tensorRestrictions_injective (U : Submodule k W) :
    Function.Injective (R.tensorRestrictions F U) := by
  intro a b h
  exact R.tensorValues_injective F U (funext fun x => Subtype.ext (congrFun h x))

theorem tensorRestrictions_image (U : Submodule k W) :
    LinearMap.range (R.tensorRestrictions F U) = Submodule.span k
      {v | ∃ (s : R.sections F) (w : W), w ∈ U ∧ v = fun x => s.val x • w} := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    induction v using TensorProduct.inductionOn with
    | tmul s w => exact Submodule.subset_span ⟨s,w.val,w.property,rfl⟩
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,w,hw,rfl⟩
    exact ⟨s ⊗ₜ[k] (⟨w,hw⟩ : U),rfl⟩

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
