import ACSP.InfiniteTranslations
import Mathlib.GroupTheory.SemidirectProduct

/-! # The generalized dihedral group of a product of prime fields -/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {κ : C →* ℤˣ}

def signAction (r : ℕ) : ℤˣ →* MulAut (Multiplicative (ℕ → ZMod r)) where
  toFun s := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ℕ → ZMod r) s)
  map_one' := MulEquiv.ext fun a =>
    congrArg Multiplicative.ofAdd (one_smul ℤˣ a.toAdd)
  map_mul' s t := MulEquiv.ext fun a =>
    congrArg Multiplicative.ofAdd (mul_smul s t a.toAdd)

abbrev Target (r : ℕ) := SemidirectProduct _ _ (signAction r)

def coordinates (r : ℕ) (x : Target r) : (ℕ → ZMod r) × ℤˣ :=
  (x.left.toAdd,x.right)

instance topology (r : ℕ) : TopologicalSpace (Target r) :=
  TopologicalSpace.induced (coordinates r) inferInstance

instance topologicalGroup (r : ℕ) : IsTopologicalGroup (Target r) := by
  have a : Continuous (fun x : Target r => x.left.toAdd) :=
    (continuous_induced_dom (f := coordinates r)).fst
  have b : Continuous (fun x : Target r => x.right) :=
    (continuous_induced_dom (f := coordinates r)).snd
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    exact ((a.comp continuous_fst).add
      ((b.comp continuous_fst).smul (a.comp continuous_snd))).prodMk
        ((b.comp continuous_fst).mul (b.comp continuous_snd))
  · apply continuous_induced_rng.mpr
    exact (b.inv.smul a.neg).prodMk b.inv

def combine (b : ℕ → cocycles κ r) : C →* Target r :=
  MonoidHom.mk' (fun x => ⟨Multiplicative.ofAdd (fun i => (b i).val x),κ x⟩)
    (fun x y => SemidirectProduct.ext
      (congrArg Multiplicative.ofAdd (funext fun i => (b i).property.1 x y)) (map_mul κ x y))

theorem continuous_combine (lc : IsLocallyConstant κ) (b : ℕ → cocycles κ r) :
    Continuous (combine b) := by
  apply continuous_induced_rng.mpr
  exact (continuous_pi fun i => (b i).property.2.continuous).prodMk lc.continuous

theorem onto_combine (s : C) (negative : κ s = -1) (b : ℕ → cocycles κ r)
    (onto : Function.Surjective (fun n : κ.ker => fun i => (b i).val n.val)) :
    Function.Surjective (combine b) := by
  intro y
  obtain ⟨x,hx⟩ : ∃ x, κ x = y.right := by
    rcases Int.units_eq_one_or y.right with h | h
    · exact ⟨1,(map_one κ).trans h.symm⟩
    · exact ⟨s,negative.trans h.symm⟩
  obtain ⟨n,hn⟩ := onto (y.left.toAdd - (combine b x).left.toAdd)
  refine ⟨n.val*x,?_⟩
  rw [map_mul]
  have e : (combine b n.val).right = 1 := MonoidHom.mem_ker.mp n.property
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left,e,map_one]
    apply Multiplicative.toAdd.injective
    exact (congrArg (fun a => a + (combine b x).left.toAdd) hn).trans (sub_add_cancel _ _)
  rw [SemidirectProduct.mul_right,e,one_mul]
  exact hx

end
end ACSP.Arithmetic.Dihedral
