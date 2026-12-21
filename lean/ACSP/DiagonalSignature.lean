import ACSP.NormalizedForm
import ACSP.RationalNorm

/-!
# Checking the signatures of the diagonal form

The distinguished coefficient is first. At the distinguished
embedding its perpendicular is positive definite. At all other
embeddings the form itself is positive definite.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype I] {d : I → Fˣ}
    {σ : F →+* ℝ}

theorem positive_on_support (hd : B.definite) (x : I → D) (nx : x ≠ 0)
    (pos : ∀ i, x i ≠ 0 → 0 < σ (d i).val)
    (c : F) (eq : (B.hermitian d).h x x = algebraMap F D c) : 0 < σ c := by
  have e : c = ∑ i, (d i).val * B.nrd (x i) := by
    apply (algebraMap F D).injective
    rw [← eq,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,nrd_scalar,← mul_assoc,Algebra.commutes]
  have good (i : I) (h : x i ≠ 0) : 0 < σ ((d i).val * B.nrd (x i)) := by
    rw [map_mul]
    exact mul_pos (pos i h) (B.positive_norm hd (Units.mk0 (x i) h) σ)
  rw [e,map_sum]
  apply Finset.sum_pos'
  · intro i _
    by_cases n : x i = 0
    · simp [n,nrd]
    exact (good i n).le
  obtain ⟨i,h⟩ := Function.ne_iff.mp nx
  exact ⟨i,Finset.mem_univ i,good i h⟩

theorem diagonal_signature [DecidableEq I] (hd : B.definite)
    (j : I) (neg : σ (d j).val < 0)
    (pos : ∀ i, i ≠ j → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) :
    Signature (B.hermitian d) σ (Pi.basisFun D I j) (d j).val := by
  refine ⟨by rw [gram_eq]; simp [gramMatrix],neg,?_,?_⟩
  · intro x nx perp
    rw [pair_axis] at perp
    have zero : x j = 0 := (mul_eq_zero.mp perp).resolve_right
      ((d j).isUnit.map (algebraMap F D)).ne_zero
    exact positive_on_support hd x nx (fun i n => pos i (fun e => n (e.symm ▸ zero)))
  intro ν ne x nx
  exact positive_on_support hd x nx (fun i _ => other ν ne i)

theorem oneNegative_signature (hd : B.definite) {a : Fˣ}
    (neg : σ a.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν a.val) (m : ℕ) :
    Signature (B.hermitian (oneNegative a m)) σ
      (Pi.basisFun D _ (Sum.inl 0)) a.val := by
  refine diagonal_signature (d := oneNegative a m) hd (Sum.inl 0) neg ?_ ?_
  · intro i ne
    rw [positive_entries _ _ _ ne,Units.val_one,map_one]
    exact zero_lt_one
  intro ν h i
  by_cases e : i = Sum.inl 0
  · subst i
    exact other ν h
  rw [positive_entries _ _ _ e,Units.val_one,map_one]
  exact zero_lt_one

end
end ACSP.Hermitian.QuaternionModel
