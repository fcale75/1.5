import ACSP.RationalAdjoint

/-!
# Extending the coefficient field of the class functions

Use a separable annihilator over ℚ. The coefficient field can be any
algebraically closed field of characteristic zero, including the algebraic
closure of ℚ₂. This does not require a comparison isomorphism with ℂ.
-/
namespace ACSP.ClassSet.Weighted
open Module Polynomial
noncomputable section

variable {I J K : Type*} [Field K] [CharZero K]

def extend (K : Type*) [Field K] [CharZero K] (x : I → ℚ) (i : I) : K :=
  algebraMap ℚ K (x i)

theorem extend_poly {A : End ℚ (I → ℚ)} {T : End K (I → K)}
    (ht : ∀ x, T (extend K x) = extend K (A x)) (p : ℚ[X]) (x : I → ℚ) :
    aeval T (p.map (algebraMap ℚ K)) (extend K x) = extend K (aeval A p x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    rw [map_C, aeval_C, aeval_C]
    change (algebraMap ℚ K a) • extend K x = extend K (a • x)
    ext i
    simp [extend]
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, hp, hq]
    ext i
    simp [extend]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_X, map_mul, map_mul, aeval_X,
      aeval_X, End.mul_apply, End.mul_apply, ht, ih]

theorem semisimple [Fintype I] {w : I → ℚ} (hw : ∀ i, 0 < w i)
    {A B : End ℚ (I → ℚ)} (h : Adj w A B) (hc : Commute A B)
    {T : End K (I → K)} (ht : ∀ x, T (extend K x) = extend K (A x)) :
    T.IsSemisimple := by
  classical
  have sep := PerfectField.separable_iff_squarefree.mpr (h.squarefree hw hc)
  apply End.isSemisimple_of_squarefree_aeval_eq_zero (sep.map (f := algebraMap ℚ K)).squarefree
  apply (Pi.basisFun K I).ext
  intro i
  have e : Pi.basisFun K I i = extend K (Pi.single i 1) := by
    ext j
    by_cases hji : j = i <;> simp [Pi.basisFun_apply, extend, hji]
  rw [e, extend_poly ht, minpoly.aeval]
  ext j
  simp [extend]

omit [CharZero K] in
theorem span [Finite I] [IsAlgClosed K] (T : J → End K (I → K))
    (hc : Pairwise (fun i j => Commute (T i) (T j))) (hs : ∀ i, (T i).IsSemisimple) :
    Submodule.span K {x : I → K | x ≠ 0 ∧ ∃ χ : J → K, ∀ i, T i x = χ i • x} = ⊤ := by
  have ht := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    T hc (fun i => End.iSup_maxGenEigenspace_eq_top (T i))
  apply top_unique
  rw [← ht]
  refine iSup_le fun χ x hx => ?_
  by_cases h : x = 0
  · rw [h]
    exact Submodule.zero_mem _
  refine Submodule.subset_span ⟨h, χ, fun i => ?_⟩
  have hi : x ∈ (T i).maxGenEigenspace (χ i) :=
    (show (⨅ j, (T j).maxGenEigenspace (χ j)) ≤ (T i).maxGenEigenspace (χ i) from
      iInf_le _ i) hx
  rw [(hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    End.mem_eigenspace_iff] at hi
  exact hi

end
end ACSP.ClassSet.Weighted
