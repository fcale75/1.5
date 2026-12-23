module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Torsion
import all OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Torsion

/-! # A bounded sequence of 2-powers meets one component twice -/
open AlgebraicGeometry CategoryTheory ConnectedComponents
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
namespace ACSP.PicardDual
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [Infinite k]

public theorem multiple_trivial (X : SchFT k) [IsProjective X.π] [Smooth X.π]
    (L K : X.X.Line) (g : ∀ n : ℕ, (K * L^((2:ℕ)^n)).GloballyGenerated ∧
      (K * (L^((2:ℕ)^n))⁻¹).GloballyGenerated) :
    ∃ n : ℕ, n ≠ 0 ∧ AlgTrivial X (n • X.X.pic L) := by
  obtain ⟨T,F,h⟩ := Bounded.family X K
  have := Components.finite_cc T.X
  have ex (i : ℕ) : ∃ t : PicCore.star k ⟶ T, atRat t F = ((2:ℕ)^i) • X.X.pic L :=
    h _ (g i).1 (g i).2
  choose t ht using ex
  let c (i : ℕ) := mk ((t i).hom default)
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ c i = c j := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite c
    exact ne.lt_or_gt.elim (fun p => ⟨_,_,p,e⟩) (fun p => ⟨_,_,p,e.symm⟩)
  have le : (2:ℕ)^i < 2^j := pow_lt_pow_right₀ (by decide) lt
  refine ⟨2^j - 2^i, by omega, ?_⟩
  rw [sub_nsmul _ le.le, ← sub_eq_add_neg, ← ht, ← ht]
  exact same_component _ _ e F

end ACSP.PicardDual
#print axioms ACSP.PicardDual.multiple_trivial
