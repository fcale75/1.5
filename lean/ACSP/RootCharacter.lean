import Mathlib.FieldTheory.Galois.Infinite
import ACSP.SeparatingSet
import ACSP.NumberFieldSelmer

/-!
# A quadratic character is given by a square root

Choose an element z of the fixed field of the kernel moved by s.
The difference z − s(z) has square in the base field. Its square
class determines the character even in an infinite Galois extension.
-/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain SquareClasses
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {χ ψ : Quadratic Gal(Ω/K)}

/-- The square root gives the quadratic character by Galois action. -/
def RootCharacter (χ : Quadratic Gal(Ω/K)) (a : Kˣ) : Prop :=
  ∃ y : Ω, y^2 = algebraMap K Ω (a : K) ∧ ∀ g, χ g = 1 ↔ g y = y

theorem root_character [IsGalois K Ω] [CharZero Ω]
    (onto : Function.Surjective χ) (lc : IsLocallyConstant χ) :
    ∃ a, RootCharacter χ a := by
  obtain ⟨s,hs⟩ := onto (Multiplicative.ofAdd (1:ZMod 2))
  have ns : χ s ≠ 1 := by rw [hs]; exact one_ne_zero (α := ZMod 2)
  let H : ClosedSubgroup Gal(Ω/K) := ⟨χ.ker,lc.isClosed_fiber 1⟩
  have no : s ∉ (IntermediateField.fixedField χ.ker).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact ns
  rw [IntermediateField.mem_fixingSubgroup_iff] at no
  push Not at no
  obtain ⟨z,mem,ne⟩ := no
  have fix (g : Gal(Ω/K)) (e : χ g = 1) : g z = z :=
    (IntermediateField.mem_fixedField_iff χ.ker _).mp mem g e
  have swap (g : Gal(Ω/K)) (e : χ g ≠ 1) : g z = s z := by
    have q := fix (s⁻¹ * g) (by rw [map_mul,map_inv,quadratic_eq e ns,inv_mul_cancel])
    simpa only [← AlgEquiv.mul_apply, mul_inv_cancel_left] using congrArg s q
  let y := z - s z
  have nz : y ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have pos (g : Gal(Ω/K)) (e : χ g = 1) : g y = y := by
    have h := swap (g * s) (by rw [map_mul,e,one_mul]; exact ns)
    rw [AlgEquiv.mul_apply] at h
    simp only [y,map_sub,fix g e,h]
  have neg (g : Gal(Ω/K)) (e : χ g ≠ 1) : g y = -y := by
    have h := fix (g * s) (by rw [map_mul]; exact quadratic_mul e ns)
    rw [AlgEquiv.mul_apply] at h
    simp only [y,map_sub,swap g e,h,neg_sub]
  have inv : y^2 ∈ Set.range (algebraMap K Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rw [map_pow]
    by_cases e : χ g = 1
    · rw [pos g e]
    rw [neg g e,neg_sq]
  obtain ⟨a,ha⟩ := inv
  have n : a ≠ 0 := by
    intro eq
    rw [eq,map_zero] at ha
    exact pow_ne_zero 2 nz ha.symm
  refine ⟨Units.mk0 a n,y,ha.symm,fun g => ⟨pos g,fun h => ?_⟩⟩
  by_contra e
  have hy : 2 * y = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h.symm.trans (neg g e)
  exact mul_ne_zero two_ne_zero nz hy

theorem RootCharacter.unique {a b : Kˣ} (ha : RootCharacter χ a)
    (hb : RootCharacter ψ b) (eq : squareClass K a = squareClass K b) :
    χ = ψ := by
  obtain ⟨x,hx,fx⟩ := ha
  obtain ⟨y,hy,fy⟩ := hb
  obtain ⟨u,hu⟩ := QuotientGroup.eq.mp eq
  change u ^ 2 = a⁻¹ * b at hu
  have h : a * u ^ 2 = b := by rw [hu,mul_inv_cancel_left]
  have sq : (x * algebraMap K Ω (u : K))^2 = y^2 := by
    rw [mul_pow,hx,hy,← map_pow,← map_mul]
    exact congrArg (algebraMap K Ω) (congrArg Units.val h)
  have nz : algebraMap K Ω (u : K) ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  apply MonoidHom.ext
  intro g
  have same : χ g = 1 ↔ ψ g = 1 := by
    have f : g (x * algebraMap K Ω (u : K)) = x * algebraMap K Ω (u : K) ↔ g x = x := by
      rw [map_mul,g.commutes,mul_left_inj' nz]
    rw [fx,fy,← f]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e|e
    · rw [e]
    rw [e,map_neg,neg_inj]
  by_cases e : χ g = 1
  · exact e.trans (same.mp e).symm
  exact quadratic_eq e (mt same.mpr e)

end
end ACSP.TwoLines
