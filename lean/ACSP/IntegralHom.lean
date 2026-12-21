import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Local integrality of rational homomorphisms

Write H for Hom(A,B) inside W = Hom(A,B) ⊗ ℚ. For an odd prime use
the reduction of the Tate modules. At two, test the map of the kernel
of multiplication by two on the universal point. In either case the
geometric input is factorization through [p] for a morphism zero on
its kernel. Cancel primes one at a time in a denominator.
-/
namespace ACSP.Inversion.Integrality
noncomputable section

variable {W : Type} [AddCommGroup W] {H L : AddSubgroup W} {p : ℕ}

/-- L imposes integrality at p. -/
def Cancels (H L : AddSubgroup W) (p : ℕ) : Prop :=
  ∀ x ∈ L, p • x ∈ H → x ∈ H

variable [IsAddTorsionFree W]

/-- The value on the universal point of A[p] belongs to B[p] over
the same algebra. This test is valid for nonreduced kernels. -/
theorem by_restriction {Y : Type} [AddCommGroup Y] (prime : p.Prime)
    (res : L →+ Y) (kill : ∀ y : Y, p • y = 0)
    (factor : ∀ x : L, x.val ∈ H → res x = 0 → ∃ z ∈ H, x.val = p • z) :
    Cancels H L p := by
  intro x hx h
  let y : L := ⟨x,hx⟩
  obtain ⟨z,hz,e⟩ := factor (p • y) h (by rw [map_nsmul, kill])
  exact (show x = z from nsmul_right_injective prime.ne_zero e).symm ▸ hz

/-- At an odd prime the reduction maps send Tate vectors to points
of order dividing p. Only surjectivity on the source is required. -/
theorem by_tate {S T X Y : Type} [AddCommGroup S] [AddCommGroup T]
    [AddCommGroup X] [AddCommGroup Y] (prime : p.Prime)
    (ρ : L →+ (S →+ T)) (π : S →+ X) (π' : T →+ Y)
    (onto : Function.Surjective π) (kill : ∀ y : Y, p • y = 0)
    (res : H → (X →+ Y))
    (compat : ∀ (x : L) (h : x.val ∈ H) a, res ⟨x.val,h⟩ (π a) = π' (ρ x a))
    (factor : ∀ x : H, res x = 0 → ∃ z ∈ H, x.val = p • z) :
    Cancels H L p := by
  intro x hx h
  let y : L := ⟨x,hx⟩
  have van : res ⟨p • x,h⟩ = 0 := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨v,rfl⟩ := onto a
    refine (compat (p • y) h v).trans ?_
    rw [map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul, kill]
    rfl
  obtain ⟨z,hz,e⟩ := factor ⟨p • x,h⟩ van
  exact (show x = z from nsmul_right_injective prime.ne_zero e).symm ▸ hz

omit [IsAddTorsionFree W] in
theorem away_two (L : ℕ → AddSubgroup W)
    (cancel : ∀ p : ℕ, p.Prime → Odd p → Cancels H (L p) p)
    (n : ℕ) (hn : n ≠ 0) (x : W) (den : n • x ∈ H)
    (integral : ∀ p : ℕ, p.Prime → Odd p → x ∈ L p) :
    ∃ c : ℕ, (2^c : ℕ) • x ∈ H := by
  induction n using Nat.recOnMul generalizing x with
  | zero => exact (hn rfl).elim
  | one => exact ⟨0, by simpa using den⟩
  | prime p hp =>
    by_cases h : p = 2
    · exact ⟨1, by rwa [pow_one, ← h]⟩
    have odd := hp.odd_of_ne_two h
    exact ⟨0, by simpa using cancel p hp odd x (integral p hp odd) den⟩
  | mul a b ha hb =>
    obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp hn
    rw [mul_smul] at den
    obtain ⟨c,hc⟩ := ha an (b • x) den
      (fun p hp odd => (L p).nsmul_mem (integral p hp odd) _)
    rw [smul_comm] at hc
    obtain ⟨d,hd⟩ := hb bn ((2^c : ℕ) • x) hc
      (fun p hp odd => (L p).nsmul_mem (integral p hp odd) _)
    exact ⟨d+c, by rwa [pow_add, mul_smul]⟩

omit [IsAddTorsionFree W] in
theorem at_two (cancel : Cancels H L 2) (x : W) (integral : x ∈ L)
    (c : ℕ) (h : (2^c : ℕ) • x ∈ H) : x ∈ H := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    rw [pow_succ', mul_smul] at h
    exact ih (cancel _ (L.nsmul_mem integral _) h)

omit [IsAddTorsionFree W] in
theorem global (L : ℕ → AddSubgroup W) (cancel : ∀ p : ℕ, p.Prime → Cancels H (L p) p)
    (x : W) (den : ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ H)
    (integral : ∀ p : ℕ, p.Prime → x ∈ L p) : x ∈ H := by
  obtain ⟨n,hn,h⟩ := den
  obtain ⟨c,hc⟩ := away_two L (fun p hp _ => cancel p hp) n hn x h
    (fun p hp _ => integral p hp)
  exact at_two (cancel 2 Nat.prime_two) _ (integral 2 Nat.prime_two) c hc

/-- Apply the criterion to a rational automorphism and its inverse. -/
theorem automorphism {B : Type} [Ring B] (O : Subring B) (L : ℕ → AddSubgroup B)
    (den : ∀ x : B, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ O)
    (cancel : ∀ p : ℕ, p.Prime → Cancels O.toAddSubgroup (L p) p)
    (g : Bˣ) (level : ∀ p : ℕ, p.Prime → g.val ∈ L p ∧ g.inv ∈ L p) :
    ∃ u : Oˣ, u.val.val = g.val ∧ u.inv.val = g.inv := by
  have f : g.val ∈ O := global L cancel _ (den _) (fun p hp => (level p hp).1)
  have b : g.inv ∈ O := global L cancel _ (den _) (fun p hp => (level p hp).2)
  exact ⟨⟨⟨_,f⟩, ⟨_,b⟩, Subtype.ext g.val_inv, Subtype.ext g.inv_val⟩,rfl,rfl⟩

end
end ACSP.Inversion.Integrality
