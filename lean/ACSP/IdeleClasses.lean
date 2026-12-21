import ACSP.FiniteClasses
import ACSP.NumberFieldSelmer

/-!
# Compact representatives modulo totally positive rational elements

The finite class group leaves one idele per ideal class. Taking a
second finite set of representatives for the signs of the principal
factor leaves only local units. No realization of an arbitrary sign
pattern is needed.
-/
namespace ACSP.ClassSet
open NumberField FractionalIdeal IsDedekindDomain Filter
open scoped nonZeroDivisors
noncomputable section

variable {F N : Type} [Field F] [NumberField F] [CommGroup N] [TopologicalSpace N]

structure Ideles (F N : Type) [Field F] [NumberField F] [CommGroup N] [TopologicalSpace N] where
  δ : Fˣ →* N
  val : HeightOneSpectrum (𝓞 F) → N →* Multiplicative ℤ
  agrees : ∀ v x, val v (δ x) = v.valuationOfNeZero x
  support : ∀ n, ∀ᶠ v in cofinite, val v n = 1
  compact : IsCompact {n | ∀ v, val v n = 1}

namespace Ideles
variable (I : Ideles F N)

def ideal (n : N) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (∏ᶠ v : HeightOneSpectrum (𝓞 F),
    (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (-(I.val v n).toAdd))
    (finprod_ne_zero fun v => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))

theorem count_ideal (n : N) (v : HeightOneSpectrum (𝓞 F)) :
    count F v (I.ideal n).val = -(I.val v n).toAdd := by
  apply count_finprod F v (fun w => -(I.val w n).toAdd)
  filter_upwards [I.support n] with w hw
  simp [hw]

def idealClass (n : N) :=
  QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range (I.ideal n)

theorem same_class {b n : N} (h : I.idealClass b = I.idealClass n) :
    ∃ x : Fˣ, ∀ v, I.val v (n / (b * I.δ x)) = 1 := by
  obtain ⟨x,hx⟩ := QuotientGroup.eq.mp h
  refine ⟨x,fun v => ?_⟩
  have a := SquareClasses.principal_count x v
  rw [hx,Units.val_mul,Units.val_inv_eq_inv_val,
    count_mul F v (inv_ne_zero (I.ideal b).ne_zero) (I.ideal n).ne_zero,
    count_inv,I.count_ideal,I.count_ideal,← I.agrees] at a
  apply Multiplicative.toAdd.injective
  rw [map_div,map_mul,toAdd_div,toAdd_mul,toAdd_one]
  omega

def signs (x : Fˣ) (σ : F →+* ℝ) : Bool := decide (0 < σ x.val)

omit [NumberField F] in
theorem positive {x y : Fˣ} (eq : signs x = signs y) (σ : F →+* ℝ) :
    0 < σ (x/y).val := by
  have h : 0 < σ x.val ↔ 0 < σ y.val := by simpa [signs] using congrFun eq σ
  rw [Units.val_div_eq_div_val,map_div₀]
  by_cases hx : 0 < σ x.val
  · exact div_pos hx (h.mp hx)
  exact div_pos_of_neg_of_neg
    (lt_of_le_of_ne (le_of_not_gt hx) ((_root_.map_ne_zero σ).mpr x.ne_zero))
    (lt_of_le_of_ne (le_of_not_gt (mt h.mpr hx)) ((_root_.map_ne_zero σ).mpr y.ne_zero))

variable [IsTopologicalGroup N]

theorem classes {G : Subgroup N}
    (pos : ∀ x : Fˣ, (∀ σ : F →+* ℝ, 0 < σ x.val) → I.δ x ∈ G) :
    CompactClasses G := by
  let _ : Finite ((FractionalIdeal (𝓞 F)⁰ F)ˣ ⧸ (toPrincipalIdeal (𝓞 F) F).range) :=
    Finite.of_surjective (ClassGroup.equiv (R := 𝓞 F) F) (ClassGroup.equiv F).surjective
  let b := fun c : Set.range I.idealClass => c.property.choose
  let s := fun t : Set.range (signs (F := F)) => t.property.choose
  let K := {n | ∀ v, I.val v n = 1}
  let C := fun c t => (fun z => b c * I.δ (s t) * z) '' K
  have cp : IsCompact (⋃ c, ⋃ t, C c t) :=
    isCompact_iUnion fun _ => isCompact_iUnion fun _ =>
      I.compact.image (continuous_const.mul continuous_id)
  refine ⟨_,cp,fun n => ?_⟩
  let c := Set.rangeFactorization I.idealClass n
  obtain ⟨x,hx⟩ := I.same_class (b := b c) (n := n) c.property.choose_spec
  let t := Set.rangeFactorization signs x
  have positive' := positive (x := x) (y := s t) t.property.choose_spec.symm
  refine ⟨_,pos _ positive',_,Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr
    ⟨t,_,hx,rfl⟩⟩,?_⟩
  rw [map_div,← mul_assoc,mul_left_comm (I.δ x / I.δ (s t)) (b c),
    div_mul_cancel,mul_comm,div_mul_cancel]

end Ideles
end
end ACSP.ClassSet
