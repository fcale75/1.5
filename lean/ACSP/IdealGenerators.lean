import ACSP.TwistDifference

/-! # Algebraic integers representing a fixed ideal class -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

/-- For x in A, divide the principal ideal (x) by A. Use zero off A. -/
def idealOf (A : A₀) (x : 𝓞 K) : Idl :=
  if h : x ∈ A.val then
    Classical.choose (show A.val ∣ Ideal.span {x} from
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  else 0

theorem idealOf_mul (A : A₀) {x : 𝓞 K} (h : x ∈ A.val) :
    A.val * idealOf A x = Ideal.span {x} := by
  rw [idealOf,dite_eq_left h]
  exact (Classical.choose_spec (show A.val ∣ Ideal.span {x} from
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))).symm

theorem idealOf_zero (A : A₀) : idealOf A 0 = 0 := by
  apply mul_left_cancel₀ (nonZeroDivisors.ne_zero A.property)
  rw [idealOf_mul A A.val.zero_mem,mul_zero]
  exact Ideal.span_singleton_eq_bot.mpr rfl

theorem idealOf_eq_iff (A : A₀) {I : Ideal (𝓞 K)} (ne : I ≠ 0) (x : 𝓞 K) :
    idealOf A x = I ↔ Ideal.span {x} = A.val * I := by
  constructor
  · intro h
    by_cases hx : x ∈ A.val
    · rw [← h,idealOf_mul A hx]
    rw [idealOf,dite_eq_right hx] at h
    exact (ne h.symm).elim
  · intro h
    have hx := (Ideal.span_singleton_le_iff_mem A.val).mp
      (Ideal.dvd_iff_le.mp (show A.val ∣ Ideal.span {x} from ⟨I,h⟩))
    apply mul_left_cancel₀ (nonZeroDivisors.ne_zero A.property)
    rw [idealOf_mul A hx,h]

theorem idealOf_norm (A : A₀) {x : 𝓞 K} (h : x ∈ A.val) :
    A.val.absNorm * (idealOf A x).absNorm = (Algebra.norm ℤ x).natAbs := by
  rw [← map_mul,idealOf_mul A h,Ideal.absNorm_span_singleton]

/-- For a nonzero ideal I, its representatives form a single unit orbit
if AI is principal, and the set is empty otherwise. -/
def generatorEquiv (A : A₀) {I : Ideal (𝓞 K)} (ne : I ≠ 0) {x : 𝓞 K}
    (hx : Ideal.span {x} = A.val * I) :
    (𝓞 K)ˣ ≃ {y : 𝓞 K // idealOf A y = I} := by
  let f := fun u : (𝓞 K)ˣ => (⟨x * u.val,(idealOf_eq_iff A ne _).mpr
    ((Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u,rfl⟩)).trans hx)⟩ :
    {y : 𝓞 K // idealOf A y = I})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · have nz : x ≠ 0 := fun z => mul_ne_zero (nonZeroDivisors.ne_zero A.property) ne
      (hx.symm.trans (Ideal.span_singleton_eq_bot.mpr z))
    exact fun _ _ h => Units.ext (mul_left_cancel₀ nz (congrArg Subtype.val h))
  · rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      (hx.trans ((idealOf_eq_iff A ne y).mp hy).symm)
    exact ⟨u,Subtype.ext hu⟩

end
end ACSP.PrimeSeries
