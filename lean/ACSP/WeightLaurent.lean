import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Determinant

/-! # A Laurent polynomial nonzero at one is nonzero off a finite set -/
namespace ACSP.Detection.WeightGroups
open Polynomial Filter
noncomputable section
variable {K : Type} [Field K]

def regular (K : Type) [Field K] : Subring (Kˣ → K) where
  carrier := {f | ∃ (n : ℕ) (p : K[X]), ∀ u : Kˣ, (u:K)^n * f u = p.eval (u:K)}
  one_mem' := ⟨0,1,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  neg_mem' := by
    rintro f ⟨n,p,h⟩
    exact ⟨n,-p,by intro u; rw [Pi.neg_apply,mul_neg,h,eval_neg]⟩
  add_mem' := by
    rintro f g ⟨n,p,h⟩ ⟨m,q,k⟩
    refine ⟨n+m,X^m*p+X^n*q,fun u => ?_⟩
    simp only [Pi.add_apply,eval_add,eval_mul,eval_pow,eval_X,← h,← k,pow_add]
    ring
  mul_mem' := by
    rintro f g ⟨n,p,h⟩ ⟨m,q,k⟩
    refine ⟨n+m,p*q,fun u => ?_⟩
    simp only [Pi.mul_apply,eval_mul,← h,← k,pow_add]
    ring

theorem constant (a : K) : (fun _ : Kˣ => a) ∈ regular K :=
  ⟨0,C a,by simp⟩

theorem power (n : ℤ) : (fun u : Kˣ => (u:K)^n) ∈ regular K := by
  cases n with
  | ofNat m => exact ⟨0,X^m,by simp⟩
  | negSucc m =>
    exact ⟨m+1,1,fun u => by simp only [zpow_negSucc,mul_inv_cancel₀ (pow_ne_zero _ u.ne_zero),eval_one]⟩

theorem regular_sum {I : Type} [Fintype I] (f : I → Kˣ → K) (h : ∀ i, f i ∈ regular K) :
    (fun u => ∑ i, f i u) ∈ regular K := by
  simpa only [← Finset.sum_apply] using (regular K).sum_mem (t := Finset.univ) (f := f)
    (fun i _ => h i)

theorem regular_det {I : Type} [Fintype I] [DecidableEq I] (A : Kˣ → Matrix I I K)
    (h : ∀ i j, (fun u => A u i j) ∈ regular K) :
    (fun u => (A u).det) ∈ regular K := by
  let M : Matrix I I (regular K) := Matrix.of fun i j => ⟨_,h i j⟩
  have eq : (fun u => (A u).det) = M.det.val := by
    funext u
    let e := (Pi.evalRingHom (fun _ : Kˣ => K) u).comp (regular K).subtype
    exact (e.map_det M).symm
  rw [eq]
  exact M.det.property

theorem generic_ne {f : Kˣ → K} (h : f ∈ regular K) (ne : f 1 ≠ 0) :
    ∀ᶠ u in cofinite, f u ≠ 0 := by
  obtain ⟨n,p,e⟩ := h
  have np : p ≠ 0 := by
    intro zero
    apply ne
    simpa [zero] using e 1
  have t : Tendsto (fun u : Kˣ => (u:K)) cofinite cofinite := Units.val_injective.tendsto_cofinite
  filter_upwards [t.eventually (eventually_eval_ne_zero_cofinite np)] with u hu
  exact fun z => hu (by rw [← e,z,mul_zero])

end
end ACSP.Detection.WeightGroups
