import ACSP.HeckeEdges
import ACSP.RationalAdjoint

/-! # The adjoint of a double coset is the inverse double coset -/
namespace ACSP.ClassSet
open DoubleCoset MulAction Module
noncomputable section

theorem Weighted.of_entries {I : Type*} [Fintype I] [DecidableEq I]
    {w : I → ℚ} {T S : End ℚ (I → ℚ)}
    (h : ∀ i j, w i * T (Pi.single j 1) i = w j * S (Pi.single i 1) j) :
    Adj w T S := by
  have expansion (A : End ℚ (I → ℚ)) (x : I → ℚ) (i : I) :
      A x i = ∑ j, x j * A (Pi.single j 1) i := by
    have e : ∑ j, x j • (Pi.single j 1 : I → ℚ) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [← e, map_sum]
    simp [Finset.sum_apply]
  intro x y
  simp only [pair, expansion T x, expansion S y, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = x j * y i * (w i * T (Pi.single j 1) i) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

def SquareFactors (G : Type*) [Group G] : Prop :=
  ∀ g : G, ∃ p : G, (∀ k, Commute (p*p) k) ∧ (∀ k, Commute ((p*g)*(p*g)) k)

variable {A : Type} [Group A] {U Γ : Subgroup A}

def classWeight (Γ U : Subgroup A) (c : Classes Γ U) : ℚ :=
  weight Γ ((1 : A) : A ⧸ U) (c.out : A ⧸ U)

namespace HeckePlace
variable [TopologicalSpace A] [IsTopologicalGroup A] (q : HeckePlace U)

include q in
theorem weight_pos (c : Classes Γ U) : 0 < classWeight Γ U c :=
  (finite_suborbits Γ q.compact q.op).weight_pos _ _

open scoped Classical in
theorem entry [DecidableEq (Classes Γ U)] (i j : Classes Γ U) :
    classWeight Γ U i * hecke ℚ Γ U q.S (Pi.single j 1) i =
    ∑ z ∈ q.neighbors i.out,
      if (j.out : A ⧸ U) ∈ orbit Γ z then classWeight Γ U i else 0 := by
  classical
  rw [q.sum_neighbors]
  change classWeight Γ U i * (∑ d ∈ q.S, (Pi.single j 1 : Classes Γ U → ℚ) (DoubleCoset.mk Γ U (i.out*d))) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [← same_class, out_eq', Pi.single_apply, mul_ite, mul_one, mul_zero]

theorem adjoint [Fintype (Classes Γ U)] (sq : SquareFactors Γ) :
    Weighted.Adj (classWeight Γ U) (hecke ℚ Γ U q.S) (hecke ℚ Γ U q.opposite.S) := by
  classical
  apply Weighted.of_entries
  intro i j
  rw [q.entry, q.opposite.entry]
  have h := finite_suborbits Γ q.compact q.op
  have e : q.opposite.opposite = q := by
    cases q
    simp [opposite]
    exact inv_inv _
  refine h.reverse_count ((1 : A) : A ⧸ U)
    (fun g x => h.invariant _ x g (sq g)) _ _ _ _
    (q.reverse i.out j.out) ?_
  simpa only [e] using q.opposite.reverse (Γ := Γ) j.out i.out

end HeckePlace
end
end ACSP.ClassSet
