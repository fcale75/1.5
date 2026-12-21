import ACSP.WeakDiagonal

/-! # Compact generation and noncompactness of the group on one coordinate -/
namespace ACSP.LocalGroups
open Detection NumberField IsDedekindDomain Matrix Sp.Line ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L}
open Hermitian Filter
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

namespace Standard
variable {v : HeightOneSpectrum (𝓞 F)} (M : Standard L v (N.n v))
local notation "P" => v.adicCompletion F

def normOneSplit : Split N P where
  v := v
  chart := M.chart
  field := RingEquiv.refl _
  det g := (congrArg Units.val (M.det g)).trans (GeneralLinearGroup.val_det_apply g)

include M in
theorem noncompact_normOne :
    ¬ IsCompact (Set.univ : Set (N.n v).ker) := by
  intro cp
  let s := M.normOneSplit
  obtain ⟨g,ng⟩ := axis_unbounded _ (cp.image s.special.symm.continuous)
  exact ng ⟨s.special g,trivial,s.special.symm_apply_apply g⟩

include M in
theorem generators_normOne :
    ∃ S : Set (N.n v).ker, IsCompact S ∧ Subgroup.closure S = ⊤ := by
  let O := (v.adicCompletionIntegers F).toSubring
  have : CompactSpace O := FiniteIdeles.local_compact v
  have op : IsOpen (O : Set P) := Valued.isOpen_integer _
  have mem (x : v.adicCompletion F) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    change Valued.v x ≤ 1 ↔ _
    rw [Valued.toNormedField.norm_le_one_iff]
  have val (x : v.adicCompletion F) : x ∈ O ∨ x⁻¹ ∈ O := by
    rw [mem, mem, norm_inv]
    exact (le_total ‖x‖ 1).imp_right (fun e => inv_le_one_of_one_le₀ e)
  obtain ⟨a,pos,small⟩ := NormedField.exists_norm_lt_one P
  let u := Units.mk0 a (norm_pos_iff.mp pos)
  obtain ⟨S,c,gen⟩ := axis_generators op val u small ((mem a).mpr small.le)
  let e : SL P ≃ₜ* (N.n v).ker := M.normOneSplit.special
  let f := e.toMulEquiv.toMonoidHom
  refine ⟨f '' S,c.image e.continuous,?_⟩
  rw [← MonoidHom.map_closure,gen,Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr e.surjective

end Standard
end
end ACSP.LocalGroups
