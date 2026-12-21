import ACSP.MilnorPlaneCell

/-! # Integral points of the open Bruhat cell on the plane -/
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

def planeLevel (v : Pl) : OpenSubgroup (Plane v) :=
  integralLevel (Oᵥ v) (Fin 1) (Valued.isOpen_integer _)

def unitCell (v : Pl) : Set (Plane v) := {g | g ∈ planeLevel v ∧ ‖C g‖ = 1}

theorem unitCell_sub : unitCell v ⊆ cell (Kᵥ v) :=
  fun _ h => norm_ne_zero_iff.mp (h.2.trans_ne one_ne_zero)

theorem unitCell_open : IsOpen (unitCell v) := by
  apply (planeLevel v).isOpen.inter
  apply isOpen_iff_mem_nhds.mpr
  intro g h
  have ct : Continuous (C (K := Kᵥ v)) := continuous_subtype_val.matrix_elem _ _
  have z : ‖C g‖ = 1 := h
  filter_upwards [ct.continuousAt.eventually
    (Metric.ball_mem_nhds (C g) zero_lt_one)] with y hy
  have lt : ‖C y - C g‖ < 1 := by rwa [← dist_eq_norm]
  rw [sub_eq_add_neg] at lt
  have e := norm_eq_of_add_norm_lt_max (x := C y) (y := -C g)
    (lt.trans_le (by rw [norm_neg,z]; exact le_max_right _ _))
  rw [norm_neg,z] at e
  exact e

theorem unit_cell_symbol {g k : Plane v} (a : g ∈ unitCell v) (b : k ∈ unitCell v)
    (c : g*k ∈ unitCell v) : (planeLaw (Kᵥ v)).c g k ∈ integralSymbols v := by
  have s (x : Plane v) (h : x ∈ unitCell v) : ‖(X x).val‖ = 1 :=
    by rw [X_lower (unitCell_sub h)]; exact h.2
  apply AddSubgroup.subset_closure
  refine ⟨X g / X (g*k),X k / X (g*k),?_,?_,rfl⟩
  · rw [Units.val_div_eq_div_val,norm_div,s g a,s _ c,div_one]
  rw [Units.val_div_eq_div_val,norm_div,s k b,s _ c,div_one]

theorem row_unit {g : Plane v} (hg : g ∈ planeLevel v) : ‖C g‖ = 1 ∨ ‖D g‖ = 1 := by
  have val (i j) : ‖g.val i j‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr (hg i j)
  by_contra! h
  have c : ‖C g‖ < 1 := lt_of_le_of_ne (val _ _) h.1
  have d : ‖D g‖ < 1 := lt_of_le_of_ne (val _ _) h.2
  have a : ‖A g * D g‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (val _ _)).trans_lt d
  have b : ‖-(B g * C g)‖ < 1 := by
    rw [norm_neg,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (val _ _)).trans_lt c
  have e := (norm_add_le_max _ _).trans_lt (max_lt a b)
  rw [← sub_eq_add_neg,Kubota.det,norm_one] at e
  exact lt_irrefl _ e

theorem y_integral (n : ℕ) : RankOne.y (0 : Fin 1) (n : Kᵥ v) ∈ planeLevel v := by
  change ∀ i j, (RankOne.y (0 : Fin 1) (n : Kᵥ v)).val i j ∈ Oᵥ v
  rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [RankOne.y,lowerShear,lower,RankOne.param,ReflectionRoot.first]

end
end ACSP.Milnor
