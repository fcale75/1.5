import ACSP.IntegralRowBasis
import ACSP.IntegralRowGroup
import ACSP.AdelicBox
import ACSP.KernelAllLevels

/-! # The integral isometries at the standard compact open level -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "u" => embed B I
local notation "δ" => FiniteIsometries.diagonal B d
local notation "M" => FiniteIsometries.factors B d

open FiniteIsometries
def standardBox : LocalGroups.Box (groups B d) :=
  ⟨(groups B d).K,fun v => isCompact_iff_compactSpace.mpr (compact_at B d v),
    Filter.Eventually.of_forall fun _ => rfl⟩

theorem integral_action (g : (H).group)
    (hg : g ∈ lattice δ (standardBox B I d).level) :
    ∀ x, ∃ y, g.val (u x) = u y := by
  intro x
  rw [membership]
  intro v
  let f := B.toLocal (algebraMap F (v.adicCompletion F))
  have hx : f ∘ (u x) ∈ LocalIsometry.vectors I (IntegralCoefficients.lattice B v) :=
    (membership B I (u x)).mp ⟨x,rfl⟩ v
  have hv : (M).loc v g ∈ integral B d v := hg v
  have a : ((M).model v ((M).loc v g)).val (f ∘ u x) ∈
      LocalIsometry.vectors I (IntegralCoefficients.lattice B v) := hv.1 hx
  rw [IsometryFactors.loc_apply,localGroup,extendGroup_point] at a
  exact a

theorem integral_entries (g : (H).group) (hg : ∀ x, ∃ y, g.val (u x) = u y) (v : Pl) :
    (M).integral v ((M).loc v g) := by
  intro i j
  rw [IsometryFactors.loc_apply,← basis_map (B.toLocal (algebraMap F (v.adicCompletion F))) i,
    localGroup,extendGroup_point]
  obtain ⟨z,hz⟩ := axes B I i
  rw [← hz]
  exact (membership B I _).mp (hg z) v j

variable (ha : B.a = -1) (hb : B.b = -1)
include ha hb in
theorem standard_everywhere (v : Pl) (g : (groups B d).G v) :
    g ∈ (groups B d).K v ↔ (M).integral v g ∧ (M).integral v g⁻¹ := by
  let σ := algebraMap F (v.adicCompletion F)
  have h : σ (-1) ∈ v.adicCompletionIntegers F := by
    rw [map_neg,map_one]
    exact neg_mem (one_mem _)
  exact LocalIsometry.integral_iff (B.localModel σ) (localDiagonal d σ)
    (IntegralCoefficients.lattice B v) (LocalAlgebras.integral_zero v)
    (LocalAlgebras.integral_one v) (IntegralCoefficients.add B v)
    (IntegralCoefficients.mul B v (ha.symm ▸ h) (hb.symm ▸ h)) g

include ha hb in
theorem standard_lattice (t : I → (T → ℤ)) (ht : ∀ i, u (t i) = Pi.basisFun D I i) :
    lattice δ (standardBox B I d).level = (lift B d u t ht).range := by
  apply Subgroup.ext
  intro g
  rw [range_iff B d u t ht (faithful B I)]
  constructor
  · exact fun hg => ⟨integral_action B I d g hg,
      integral_action B I d g⁻¹ ((lattice δ (standardBox B I d).level).inv_mem hg)⟩
  rintro ⟨a,b⟩ v
  apply (standard_everywhere B I d ha hb v ((M).loc v g)).mpr
  refine ⟨integral_entries B I d g a v,?_⟩
  rw [← map_inv]
  exact integral_entries B I d g⁻¹ b v

include ha hb in
theorem generated (h : Group.FG (ShortCover.isometries (pairing B d u))) : Generated δ := by
  choose t ht using axes B I
  refine ⟨(standardBox B I d).level,(standardBox B I d).level_compact,?_⟩
  rw [standard_lattice B I d ha hb t ht]
  exact Group.fg_of_surjective (f := (lift B d u t ht).rangeRestrict)
    (lift B d u t ht).rangeRestrict_surjective

end
end ACSP.Arithmetic.IntegralRows
