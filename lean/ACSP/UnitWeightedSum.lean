import ACSP.IdealGenerators

/-! # Rewriting a sum over one ideal class as a weighted lattice sum -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

structure UnitWeight (K : Type) [Field K] [NumberField K] where
  val : 𝓞 K → ℝ
  pos : ∀ x, 0 ≤ val x
  total : ∀ x : 𝓞 K, x ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => val (x*u.val)) 1

def classPart (A : A₀) {M : Type} [Zero M] (f : Idl → M) (I : Idl) : M :=
  if Submodule.IsPrincipal (A.val * I) then f I else 0

omit [NumberField K] in
theorem classPart_summable {f : Ideal (𝓞 K) → ℂ} (hf : Summable f) (A : A₀) :
    Summable (classPart A f) := by
  apply hf.norm.of_norm_bounded
  intro I
  unfold classPart
  split <;> simp

namespace UnitWeight
variable (W : UnitWeight K) (A : (Ideal (𝓞 K))⁰)

def term (f : Idl → ℂ) (x : 𝓞 K) : ℂ := W.val x * f (idealOf A x)

theorem fiber {f : Ideal (𝓞 K) → ℝ} (zero : f ⊥ = 0) (I : Idl) :
    HasSum (fun x : {y // idealOf A y = I} => W.val x.val * f I) (classPart A f I) := by
  by_cases h : I = 0
  · subst I
    simp [zero,classPart]
  unfold classPart
  split
  · next principal =>
      obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp principal
      have nz : x ≠ 0 := fun z => mul_ne_zero (nonZeroDivisors.ne_zero A.property) h
        (hx.trans (Ideal.span_singleton_eq_bot.mpr z))
      rw [← (generatorEquiv A h hx.symm).hasSum_iff]
      have m := (W.total x nz).mul_right (f I)
      rw [one_mul] at m
      exact m
  · next no =>
      have : IsEmpty {y // idealOf A y = I} :=
        ⟨fun x => no ((Submodule.isPrincipal_iff _).mpr ⟨x.val,((idealOf_eq_iff A h x.val).mp x.property).symm⟩)⟩
      exact hasSum_zero.congr_fun (fun x => isEmptyElim x)

theorem norm_fiber {f : Ideal (𝓞 K) → ℂ} (zero : f ⊥ = 0) (I : Idl) :
    HasSum (fun x : {y // idealOf A y = I} => ‖W.term A f x.val‖) ‖classPart A f I‖ := by
  have h := W.fiber A (f := fun I => ‖f I‖) (by simp [zero]) I
  have eq : classPart A (fun J => ‖f J‖) I = ‖classPart A f I‖ := by
    unfold classPart
    split <;> simp
  rw [eq] at h
  exact h.congr_fun (fun x => by
    simp only [term,x.property,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.pos _)])

theorem term_fiber {f : Ideal (𝓞 K) → ℂ} (zero : f ⊥ = 0) (I : Idl) :
    HasSum (fun x : {y // idealOf A y = I} => W.term A f x.val) (classPart A f I) := by
  have h := (Complex.hasSum_ofReal.mpr
    (W.fiber A (f := fun J => if J = 0 then 0 else 1) (by simp) I)).mul_right (f I)
  have eq : Complex.ofReal (classPart A (fun J => if J = 0 then (0:ℝ) else 1) I) * f I = classPart A f I := by
    by_cases e : I = ⊥ <;> simp [classPart,e,zero]
    split <;> simp
  rw [eq] at h
  apply h.congr_fun
  intro x
  by_cases e : I = ⊥ <;> simp [term,x.property,e,zero]

/-- In each fiber the total weight is one, with zero contribution
when there is no generator. Summing absolute values justifies regrouping. -/
theorem sum {f : Ideal (𝓞 K) → ℂ} (hf : Summable f) (zero : f ⊥ = 0) :
    HasSum (W.term A f) (∑' I, classPart A f I) := by
  let e := Equiv.sigmaFiberEquiv (idealOf A)
  rw [← e.hasSum_iff]
  have su : Summable (W.term A f ∘ e) := by
    apply summable_norm_iff.mp
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun I => (W.norm_fiber A zero I).summable,?_⟩
    exact (classPart_summable hf A).norm.congr (fun I => (W.norm_fiber A zero I).tsum_eq.symm)
  rw [(su.hasSum.sigma (g := classPart A f) (fun I => W.term_fiber A zero I)).tsum_eq]
  exact su.hasSum

end UnitWeight

end
end ACSP.PrimeSeries
