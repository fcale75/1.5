import ACSP.InertiaExtension
import ACSP.DivisionReduction

/-! # The residue action on the embedded number field -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles
namespace AtOdd
open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
variable (C : FiniteIdeles.Reciprocity F)


theorem maximal_small (L : Type) [NormedField L] [IsUltrametricDist L] :
    (smallIdeal L).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  refine ⟨?_,?_⟩
  · change ¬ ‖(1:L)‖ < 1
    simp
  · intro J x _ hx mem
    have ge : 1 ≤ ‖x.val‖ := le_of_not_gt hx
    have ne := norm_pos_iff.mp (zero_lt_one.trans_le ge)
    let y : order L := ⟨x.val⁻¹,by
      change ‖x.val⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ ge⟩
    have e : y*x = 1 := Subtype.ext (inv_mul_cancel₀ ne)
    exact e ▸ J.mul_mem_left y mem

theorem usualInertia.residue (h : usualInertia C) : Nonempty (Residues C v) := by
  let R := (order Ω).comap (C.embed v)
  let m := smallIdeal Ω
  have : m.IsMaximal := maximal_small _
  let ι := ((C.embed v).comp R.subtype).codRestrict (order Ω) (fun x => x.property)
  let := Ideal.Quotient.field m
  refine ⟨⟨R,?_,order Ω ⧸ m,(Ideal.Quotient.mk m).comp ι,?_,?_⟩⟩
  · intro x
    by_cases hx : ‖C.embed v x‖ ≤ 1
    · exact Or.inl hx
    right
    change ‖C.embed v x⁻¹‖ ≤ 1
    rw [map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
  · intro a ha
    let t := FiniteIdeles.component v ((data F).δ a)
    have ht : ‖t.val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ha.1
    have hi : ‖(t⁻¹).val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ha.2
    have hn : ‖C.embed v (algebraMap F (AlgebraicClosure F) a.val)‖ = 1 := by
      rw [C.base,LocalInertia.norm_base]
      change ‖t.val‖ = 1
      rw [Units.val_inv_eq_inv_val,norm_inv] at hi
      exact le_antisymm ht ((inv_le_one₀ (norm_pos_iff.mpr t.ne_zero)).mp hi)
    exact ⟨⟨_,hn.le⟩,rfl,fun e => hn.not_lt (Ideal.Quotient.eq_zero_iff_mem.mp e)⟩
  · intro g hg x y eq
    rw [h v] at hg
    obtain ⟨f,hf,rfl⟩ := hg
    apply Ideal.Quotient.eq.mpr
    change ‖C.embed v x.val - C.embed v y.val‖ < 1
    rw [← eq,C.decomposition_action,norm_sub_rev]
    exact hf _ x.property

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

