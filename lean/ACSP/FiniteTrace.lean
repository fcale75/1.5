import ACSP.DiagonalPrecision

/-!
# Trace duality at finite depth

A character of the ring of integers trivial on bO is obtained by
pairing with a single element of O and dividing by b. This follows
from the same character interpolation used for the ambient field.
For matrices the individual coefficients are recovered on the
transposed elementary matrices.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {F k I : Type*} [Field F] [Field k] [TopologicalSpace F] [IsTopologicalRing F]
    {O : Subring F} [CompactSpace O] {ψ : F → kˣ}
    (smooth : IsLocallyConstant ψ) (add : ∀ z w, ψ (z+w) = ψ z * ψ w)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {b : O} (nz : b.val ≠ 0)

include smooth add conductor nz in
theorem finite_dual (χ : O → kˣ) (plus : ∀ z w, χ (z+w) = χ z * χ w)
    (trivial : ∀ z, χ (b*z) = 1) :
    ∃ a : O, ∀ z, χ z = ψ (b.val⁻¹ * (z*a).val) := by
  let e : O → Multiplicative O →* k := fun z => {
    toFun := fun a => (ψ (b.val⁻¹ * z.val * a.toAdd.val) : k)
    map_one' := by
      change (ψ (_ * (0 : O).val) : k) = 1
      rw [Subring.coe_zero,mul_zero,Duality.zero add,Units.val_one]
    map_mul' := by
      intro a c
      change (ψ (_ * (a.toAdd + c.toAdd).val) : k) = _
      rw [Subring.coe_add,mul_add,add,Units.val_mul]
  }
  let v := fun z => (χ z : k)
  have compat : Function.FactorsThrough v e := by
    intro z w eq
    have mem : b.val⁻¹ * (z-w).val ∈ O := by
      apply conductor
      intro u
      have h : ψ (b.val⁻¹ * z.val * u.val) = ψ (b.val⁻¹ * w.val * u.val) :=
        Units.ext (DFunLike.congr_fun eq (Multiplicative.ofAdd u))
      apply mul_right_cancel (b := ψ (b.val⁻¹ * w.val * u.val))
      rw [← add,show (z-w).val = z.val - w.val by rfl,mul_sub,sub_mul,sub_add_cancel,h,one_mul]
    let q : O := ⟨_,mem⟩
    have div : b * q = z-w := Subtype.ext (mul_inv_cancel_left₀ nz _)
    have ht := plus (z-w) w
    rw [sub_add_cancel,← div,trivial,one_mul] at ht
    exact congrArg Units.val ht
  obtain ⟨l,hl⟩ := Duality.interpolation e v compat
  have lc (z : O) : IsLocallyConstant ((e z : Multiplicative O → k) ∘ Multiplicative.ofAdd) :=
    (smooth.comp_continuous (continuous_const.mul continuous_subtype_val :
      Continuous (fun u : O => b.val⁻¹ * z.val * u.val))).comp Units.val
  have mul (z w : O) :
      (e (z+w) : Multiplicative O → k) = (e z : Multiplicative O → k) * e w := by
    ext a
    change (ψ (b.val⁻¹ * (z+w).val * a.toAdd.val) : k) = _
    rw [Subring.coe_add,mul_add,add_mul,add,Units.val_mul]
    rfl
  obtain ⟨u,hu⟩ := Duality.evaluation Multiplicative.ofAdd Multiplicative.ofAdd.surjective
    (fun z => (e z : Multiplicative O → k)) v lc mul
    (fun z w => by simp [v,plus]) (χ 0).ne_zero l hl
  refine ⟨u,fun z => ?_⟩
  rw [Subring.coe_mul,← mul_assoc]
  exact (Units.ext (hu z)).symm

variable [Fintype I] [DecidableEq I] [Nonempty I]

include smooth add conductor nz in
theorem finite_trace_dual (χ : Matrix I I O → kˣ) (plus : ∀ X Y, χ (X+Y) = χ X * χ Y)
    (trivial : ∀ X, χ (b • X) = 1) :
    ∃ M : Matrix I I O, ∀ X, χ X = ψ (b.val⁻¹ * (trace (M * X)).val) := by
  have entry (i j : I) : ∃ a : O, ∀ z, χ (single j i z) = ψ (b.val⁻¹ * (z*a).val) := by
    apply finite_dual smooth add conductor nz (fun z => χ (single j i z))
    · intro z w
      rw [single_add,plus]
    · intro z
      simpa only [smul_single,smul_eq_mul] using trivial (single j i z)
  choose a ha using entry
  refine ⟨of a,fun X => ?_⟩
  induction X using Matrix.induction_on with
  | h_add X Y hX hY =>
    rw [plus,Matrix.mul_add,trace_add,Subring.coe_add,mul_add,add,hX,hY]
  | h_std_basis i j z =>
    rw [trace_mul_comm,trace_single_mul,smul_eq_mul]
    exact ha _ _ _

end ACSP.Picard
