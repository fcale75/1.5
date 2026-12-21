import ACSP.OddTraceScale
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integrality of the trace on the local integers

A compact subring in a finite extension of ℚₚ is a finite ℤₚ-module.
For each basis coordinate take an upper bound on the compact set and
rescale that basis vector. The ring lies inside the resulting lattice.
-/
namespace ACSP.Sp.Parameter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P : Type} [NontriviallyNormedField P]
    [Algebra ℚ_[p] P] [ContinuousSMul ℚ_[p] P] [FiniteDimensional ℚ_[p] P]

omit [FiniteDimensional ℚ_[p] P] in
theorem integral_base (O : Subring P) (cp : IsCompact (O : Set P)) (z : ℤ_[p]) :
    algebraMap ℚ_[p] P z.val ∈ O := by
  induction z using DenseRange.induction_on PadicInt.denseRange_natCast with
  | hp =>
    have cv : Continuous (fun y : ℤ_[p] => y.val) := continuous_subtype_val
    exact cp.isClosed.preimage ((continuous_algebraMap ℚ_[p] P).comp cv)
  | ih n => rw [PadicInt.coe_natCast, map_natCast]; exact natCast_mem O _

theorem trace_mem (O : Subring P) (cp : IsCompact (O : Set P)) (x : P) (hx : x ∈ O) :
    Algebra.trace ℚ_[p] P x ∈ PadicInt.subring p := by
  let : Algebra ℤ_[p] P :=
    ((algebraMap ℚ_[p] P).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : IsScalarTower ℤ_[p] ℚ_[p] P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S : Subalgebra ℤ_[p] P :=
    { O.toSubsemiring with
      algebraMap_mem' := fun z => integral_base O cp z }
  let b := Module.finBasis ℚ_[p] P
  have bound (i : Fin (Module.finrank ℚ_[p] P)) :
      ∃ a : ℚ_[p], a ≠ 0 ∧ ∀ y ∈ O, ‖b.coord i y‖ ≤ ‖a‖ := by
    obtain ⟨y,_,h⟩ := cp.exists_isMaxOn ⟨0,O.zero_mem⟩
      (b.coord i).continuous_of_finiteDimensional.norm.continuousOn
    by_cases z : b.coord i y = 0
    · refine ⟨1,one_ne_zero,fun t ht => (h ht).trans ?_⟩
      simp [z]
    exact ⟨_,z,fun _ ht => h ht⟩
  choose a nz bound using bound
  let L := Submodule.span ℤ_[p] (Set.range (fun i => a i • b i))
  have incl : S.toSubmodule ≤ L := by
    intro y hy
    rw [← b.sum_repr y]
    apply L.sum_mem
    intro i _
    let c : ℤ_[p] := ⟨b.coord i y / a i,by
      rw [norm_div, div_le_one (norm_pos_iff.mpr (nz i))]
      exact bound i y hy⟩
    have mem := L.smul_mem c (Submodule.subset_span ⟨i,rfl⟩ : a i • b i ∈ L)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] P, ← Algebra.smul_def] at mem
    change (b.coord i y / a i) • a i • b i ∈ L at mem
    rwa [smul_smul, div_mul_cancel₀ _ (nz i), Module.Basis.coord_apply] at mem
  have : IsNoetherian ℤ_[p] L :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  have : IsNoetherian ℤ_[p] S.toSubmodule := isNoetherian_of_le incl
  have fg : S.toSubmodule.FG := Module.Finite.iff_fg.mp inferInstance
  have hi := IsIntegral.of_mem_of_fg S fg x hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ_[p]) hi)
  rw [← hz]
  exact z.property

end
end ACSP.Sp.Parameter
