import ACSP.SplitPrime
import ACSP.UnitaryRoots

/-!
# Complete splitting in the quadratic field

Every embedding of F into the algebraic closure of the local
field takes its values in the local field. One extension for each
such embedding already suffices, since the two possible images of
the square root differ by sign.
-/
namespace ACSP.Auxiliary
open NumberField QuadraticAlgebra Polynomial
noncomputable section
variable {F : Type} [Field F] [NumberField F] {t : ℕ} [Fact t.Prime]
    {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "L" => AlgebraicClosure ℚ_[t]
local instance : NumberField E := NumberField.of_module_finite F E

theorem SplitAt.of_extensions (st : SplitAt F t)
    (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t])
    (ext : ∀ i (x : F), τ i (algebraMap F E x) = i x) : SplitAt E t := by
  classical
  let j := algebraMap ℚ_[t] (AlgebraicClosure ℚ_[t])
  intro z
  apply Splits.of_splits_map j (IsAlgClosed.splits _)
  intro u hu
  rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq] at hu
  have root : u ∈ (minpoly ℚ z).rootSet (L) := by
    simpa only [rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,aroots_def]
      using hu
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly_of_splits (L)
    (fun _ => IsAlgClosed.splits _)] at root
  obtain ⟨φ,rfl⟩ := root
  let r := φ.comp (IsScalarTower.toAlgHom ℚ F E)
  have inside (x : F) : r x ∈ j.range := by
    apply ((IsIntegral.of_finite ℚ x).map r).mem_range_algebraMap_of_minpoly_splits
    rw [minpoly.algHom_eq r r.injective]
    exact st x
  choose f hf using (show ∀ x, ∃ y, j y = r x from inside)
  let i : F →ₐ[ℚ] ℚ_[t] := {
    toFun := f
    map_zero' := j.injective (by rw [hf,map_zero,map_zero])
    map_one' := j.injective (by rw [hf,map_one,map_one])
    map_add' := fun x y => j.injective (by rw [hf,map_add,map_add,hf,hf])
    map_mul' := fun x y => j.injective (by rw [hf,map_mul,map_mul,hf,hf])
    commutes' := fun x => j.injective (by rw [hf,r.commutes,← IsScalarTower.algebraMap_apply]) }
  have agree (x : F) : j (i x) = r x := hf x
  have sq : φ (omega : E) ^ 2 = j (τ i omega) ^ 2 := by
    rw [← map_pow,← map_pow,← map_pow,pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,
      map_zero,zero_mul,add_zero,ext,agree]
    rfl
  have w : φ (omega : E) ∈ j.range := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact ⟨τ i omega,h.symm⟩
    exact ⟨-τ i omega,by rw [map_neg,h]⟩
  change φ z ∈ j.range
  obtain ⟨x,y⟩ := z
  rw [mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul]
  exact j.range.add_mem (inside x) (j.range.mul_mem (inside y) w)

end
end ACSP.Auxiliary
