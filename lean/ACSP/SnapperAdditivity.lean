import ACSP.SnapperBounded
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Inversion.ProjectivePair.Cech Module
noncomputable section
set_option maxHeartbeats 2400000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
    {S : ShortComplex X.Modules} (e : S.ShortExact)


theorem ranks {A B C : Type 1} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] [Module.Finite k B]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C} (ex : Function.Exact f g) :
    (finrank k B : ℤ) = finrank k g.range + (finrank k f.range : ℤ) := by
  rw [← LinearMap.exact_iff.mp ex,← Nat.cast_add,g.finrank_range_add_finrank_ker]

variable {p} {d : ℕ}

theorem partial_sum (a : bounded p d S.X₁) (b : bounded p d S.X₂) (n : ℕ) :
    coherentEuler p n S.X₁ + coherentEuler p n S.X₃ - coherentEuler p n S.X₂ =
      (-1 : ℤ)^n * finrank k (connecting p e n).range := by
  have c := bounded.quotient e a b
  have step (j : ℕ) : (dimension p S.X₃ j : ℤ) - dimension p S.X₂ j =
      (finrank k (connecting p e j).range : ℤ) - finrank k (cohomologyMap p j S.f).range := by
    have := b.1 j
    have := c.1 j
    rw [dimension,dimension,ranks (exact_right p e j),ranks (exact_middle p e j)]
    ring
  induction n with
  | zero =>
    have h := step 0
    rw [LinearMap.finrank_range_of_inj (initial p e)] at h
    simp only [coherentEuler,Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul]
    unfold dimension at *
    omega
  | succ n ih =>
    have := a.1 (n+1)
    have h : (dimension p S.X₁ (n+1) : ℤ) + dimension p S.X₃ (n+1) - dimension p S.X₂ (n+1) =
        finrank k (connecting p e (n+1)).range + (finrank k (connecting p e n).range : ℤ) := by
      have h := step (n+1)
      unfold dimension at *
      rw [ranks (exact_left p e n)]
      omega
    unfold coherentEuler at ih ⊢
    rw [Finset.sum_range_succ _ (n+1),Finset.sum_range_succ _ (n+1),Finset.sum_range_succ _ (n+1),pow_succ]
    linear_combination ih - (-1:ℤ)^n * h

include e in
theorem additive (a : bounded p d S.X₁) (b : bounded p d S.X₂) :
    coherentEuler p d S.X₁ + coherentEuler p d S.X₃ = coherentEuler p d S.X₂ := by
  have := a.2 (d+1) (by omega)
  have h := partial_sum e a b d
  rw [finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero] at h
  exact sub_eq_zero.mp h

end
end ACSP.Polarization.Snapper
