import ACSP.DihedralImages
import ACSP.CompletionCriterion
import ACSP.EvaluationAction
import Mathlib.FieldTheory.Finite.Basic

/-! # Finite image of the affine action over an algebraic extension of a finite field -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}

def dilation (k : Type) [Field k] : kˣ →* MulAut (Multiplicative k) where
  toFun s := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv k s)
  map_one' := MulEquiv.ext fun a => congrArg Multiplicative.ofAdd (one_smul kˣ a.toAdd)
  map_mul' s t := MulEquiv.ext fun a => congrArg Multiplicative.ofAdd (mul_smul s t a.toAdd)

abbrev Aff (k : Type) [Field k] := SemidirectProduct _ _ (dilation k)

def shift (x : Aff k) := x.left.toAdd
def lin (x : Aff k) : k := x.right.val

theorem shift_mul (x y : Aff k) : shift (x*y) = shift x + lin x * shift y := rfl
theorem lin_mul (x y : Aff k) : lin (x*y) = lin x * lin y := rfl

theorem aff_ext {x y : Aff k} (a : shift x = shift y) (b : lin x = lin y) : x = y :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective a) (Units.ext b)

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group.FG R]

include F in
theorem finite_affine (f : R →* Aff k) : Finite f.range := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG R)
  let T := (lin ∘ f) '' S ∪ (shift ∘ f) '' S
  have : Finite T := (fin.image _).union (fin.image _)
  let K := IntermediateField.adjoin F T
  have : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have : Finite K := Module.finite_of_finite F
  have mem (x : R) : lin (f x) ∈ K ∧ shift (f x) ∈ K := by
    have hx : x ∈ Subgroup.closure S := gen.symm ▸ Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨IntermediateField.subset_adjoin F T (Or.inl ⟨x,hx,rfl⟩),
        IntermediateField.subset_adjoin F T (Or.inr ⟨x,hx,rfl⟩)⟩
    | one =>
      rw [map_one]
      exact ⟨K.one_mem,K.zero_mem⟩
    | mul x y _ _ a b =>
      rw [map_mul,lin_mul,shift_mul]
      exact ⟨K.mul_mem a.1 b.1,K.add_mem a.2 (K.mul_mem a.1 b.2)⟩
    | inv x _ a =>
      rw [map_inv]
      have h : ((f x).right⁻¹ : kˣ).val ∈ K := by
        rw [Units.val_inv_eq_inv_val]
        exact K.inv_mem a.1
      exact ⟨h,K.mul_mem h (K.neg_mem a.2)⟩
  have both (x : f.range) : lin x.val ∈ K ∧ shift x.val ∈ K := by
    obtain ⟨_,y,rfl⟩ := x
    exact mem y
  let j (x : f.range) : K × K := (⟨_,(both x).1⟩,⟨_,(both x).2⟩)
  exact Finite.of_injective j (fun _ _ h => Subtype.ext (aff_ext
    (congrArg (fun z : K × K => z.2.val) h) (congrArg (fun z : K × K => z.1.val) h)))

include F in
theorem affine_extension (f : R →* Aff k) :
    ∃ φ : Hat R →* Aff k, IsLocallyConstant φ ∧ ∀ x, φ (inclusion R x) = f x := by
  have := finite_affine F f
  let _ : TopologicalSpace f.range := ⊥
  have : DiscreteTopology f.range := ⟨rfl⟩
  have : CompactSpace f.range := isCompact_univ_iff.mp Set.finite_univ.isCompact
  let q := hatMap f.rangeRestrict
  have lc : IsLocallyConstant q := (IsLocallyConstant.iff_continuous _).mpr
    (hatMap_continuous f.rangeRestrict)
  exact ⟨f.range.subtype.comp q,lc.comp Subtype.val,
    fun x => congrArg Subtype.val (hatMap_apply f.rangeRestrict x)⟩

end
end ACSP.Arithmetic.Dihedral
