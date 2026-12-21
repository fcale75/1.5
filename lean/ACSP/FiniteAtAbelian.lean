import ACSP.InvertedProductBound
import ACSP.FiniteInvertedAction

/-! # Finiteness using only the local second cohomology and ACSP after inversion -/
namespace ACSP.Arithmetic
open Topology Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R : Type} [Group R]
variable {ι : Type} {N : LocalGroups ι} {δ : R →* N.H} {V : OpenSubgroup N.H}
    [SecondCountableTopology N.H]

theorem PrimeInvariance.finite_at_abelian (h : PrimeInvariance δ V)
    (cp : IsCompact (V : Set N.H)) {v : ι} (normal : CentralOrFull (N.G v))
    (higher : FiniteAbAway δ v) (fin : Finite (LocalH2 (N.G v))) :
    Finite (Ab (congruence δ V cp).ker) := by
  have := h.perfect
  have onto : Function.Surjective (N.factor v).proj :=
    fun y => ⟨(N.factor v).incl y,(N.factor v).left y⟩
  have : Group.IsPerfect (N.G v) := perfect_local ((N.factor v).proj.comp δ)
    (onto.denseRange.comp h.dense (N.projection v)) normal
  have k : IsCompact (N.K v : Set (N.G v)) := isCompact_iff_compactSpace.mpr (N.compact v)
  have := k.locallyCompactSpace_of_mem_nhds_of_group ((N.K v).isOpen.mem_nhds (N.K v).one_mem)
  have := (N.factor v).normal
  have := factor_closed (N.factor v) (N.inclusion v) (N.projection v)
  obtain ⟨W,cw,hf⟩ := higher
  have div := h.dvd_after_inversion cp (N.factor v) (N.inclusion v) (N.projection v) W cw
  exact Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero
    (Nat.mul_pos Nat.card_pos Nat.card_pos).ne' div)

end
end ACSP.Arithmetic
