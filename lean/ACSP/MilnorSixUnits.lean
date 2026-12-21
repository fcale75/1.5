import ACSP.MilnorUnitCell
import ACSP.NormUnitParity

/-! # Seven lower unipotents suffice at almost every finite place -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v

open Matrix Sp Sp.Parameter IsUltrametricDist
attribute [local instance] Sp.symplectic_topology Sp.symplectic_second
local notation "Plane" v:max => GroupSp (Fin 1) (Kᵥ v)
local notation "Oᵥ" v:max => ValuationSubring.toSubring (HeightOneSpectrum.adicCompletionIntegers F v)
variable {v : HeightOneSpectrum (𝓞 F)}


theorem separate_seven : ∀ᶠ v : Pl in cofinite, ∀ i j : Fin 7, i ≠ j →
    ‖(i.val : Kᵥ v) - (j.val : Kᵥ v)‖ = 1 := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ ne => (ne h).elim
  have nz : (i.val : F) - (j.val : F) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (mt Fin.ext h : i.val ≠ j.val))
  filter_upwards [QuadraticForms.unit_outside nz] with v e
  intro _
  rwa [map_sub,map_natCast,map_natCast] at e

theorem six_unitCell (sep : ∀ i j : Fin 7, i ≠ j →
    ‖(i.val : Kᵥ v) - (j.val : Kᵥ v)‖ = 1) :
    SixTranslates (unitCell v) (planeLevel v).toSubgroup := by
  apply six_by_points (fun i => RankOne.y (0 : Fin 1) (i.val : Kᵥ v))
  intro g hg i j hi hj
  by_contra ne
  have small (n : ℕ) (bad : g * RankOne.y (0 : Fin 1) (n : Kᵥ v) ∉ unitCell v) :
      ‖C g + D g * (n : Kᵥ v)‖ < 1 := by
    have hy := (planeLevel v).mul_mem hg (y_integral n)
    rw [← row_after]
    exact lt_of_le_of_ne (Valued.toNormedField.norm_le_one_iff.mpr
      (hy (.inr 0) (.inl 0))) (fun e => bad ⟨hy,e⟩)
  have sub {a b : Kᵥ v} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a-b‖ < 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))
  have d := sub (small _ hi) (small _ hj)
  rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,sep i j ne,mul_one] at d
  have le : ‖(i.val : Kᵥ v)‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr (show (i.val : Kᵥ v) ∈ Oᵥ v by simp)
  have c := sub (small _ hi) (show ‖D g * (i.val : Kᵥ v)‖ < 1 by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) le).trans_lt d)
  rw [add_sub_cancel_right] at c
  exact (row_unit hg).elim c.ne d.ne


end
end ACSP.Milnor
