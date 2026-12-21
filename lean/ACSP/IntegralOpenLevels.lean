import ACSP.PrincipalNeighborhood
import ACSP.QuaternionicIntegralModel
import ACSP.SmallCircle

/-! # Principal matrix levels and compact open levels give the same topology -/
namespace ACSP.Arithmetic.IntegralRows
open Topology Filter Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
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

local notation "U" => (LocalGroups.Box.level (standardBox B I d))
local notation "Γ" => lattice (FiniteIsometries.diagonal B d) (LocalGroups.Box.level (standardBox B I d))
open scoped Classical


open Levels
local notation "cp" => LocalGroups.Box.level_compact (standardBox B I d)
local notation "A" => representation B I d
local notation "L" => FiniteIsometries.groups B d
variable [CharZero D]
set_option maxHeartbeats 1200000

theorem open_contains_principal (W : OpenSubgroup (L).H) :
    ∃ n : ℕ+, ∀ x ∈ (Principal.subgroup A n).toSubgroup, δ x.val ∈ W := by
  let f := (U).toSubgroup.subtype.comp (congruence δ U cp)
  have ct : Continuous f := continuous_subtype_val.comp (congruence_continuous δ U cp)
  have sub : (Principal.kernel A : Set (Hat Γ)) ⊆ f ⁻¹' (W : Set (L).H) := by
    rw [kernel_eq]
    intro x hx
    change (congruence δ U cp x).val ∈ W
    rw [MonoidHom.mem_ker.mp hx]
    exact W.one_mem
  obtain ⟨n,hn⟩ := Principal.inside_open A (W.isOpen.preimage ct) sub
  refine ⟨n,fun x hx => ?_⟩
  have h : (congruence δ U cp (inclusion Γ x)).val ∈ W := hn x hx
  rw [congruence_apply] at h
  exact h

theorem principal_contains_open (n : ℕ+) :
    ∃ W : OpenSubgroup (L).H, lattice δ W ≤ (Principal.subgroup A n).toSubgroup.map (Γ).subtype := by
  have op := (U).isOpen.isOpenMap_subtype_val _ (testSet_clopen B I d n).2
  obtain ⟨N,o,hN⟩ := Kernel.open_inside (U).toSubgroup (U).isOpen cp op
    ⟨1,testSet_one B I d n,rfl⟩
  refine ⟨⟨N,o⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := hN (show δ x ∈ N from hx)
  let g : Γ := ⟨x,show δ x ∈ U from (show y.val = δ x from e) ▸ y.property⟩
  refine ⟨g,(Principal.inclusion_mem A n g).mp ?_,rfl⟩
  apply (reduction_iff B I d n (inclusion Γ g)).mpr
  rw [congruence_apply,show atLevel δ (U).toSubgroup g = y from Subtype.ext e.symm]
  exact hy

end
end ACSP.Arithmetic.IntegralRows
