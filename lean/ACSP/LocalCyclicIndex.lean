import ACSP.LocalAnnulus
import ACSP.LocalNormalBasis
import ACSP.CyclicNormOrder
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! # The norm index of a cyclic extension of local fields

Exponentiating a sufficiently small lattice on a normal basis gives
a regular representation inside the units. Adjoin one element of
the base field of nonzero valuation. The resulting group has finite
index, so Hilbert 90 and the Herbrand quotient give the assertion.
-/
namespace ACSP.LocalIndex
open Filter Topology
noncomputable section
variable (K L : Type) [NontriviallyNormedField K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
local notation "N" => Units.map (Algebra.norm K (S := L))

theorem open_norm [CompleteSpace K] : IsOpen ((N).range : Set Kˣ) := by
  let d := Module.finrank K L
  have pos : 0 < d := Module.finrank_pos
  have near : ∀ᶠ y in 𝓝 (1:K), ∃ x : K, x ≠ 0 ∧ x^d = y := by
    rw [← (LocalPower.power K K pos).1,eventually_map]
    filter_upwards [eventually_ne_nhds one_ne_zero] with x hx
    exact ⟨x,hx,rfl⟩
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [(Units.continuous_val.tendsto (1:Kˣ)).eventually near] with y hy
  obtain ⟨x,hx,e⟩ := hy
  exact ⟨inc K L (Units.mk0 x hx),Units.ext ((Algebra.norm_algebraMap (S := L) x).trans e)⟩

variable [IsUltrametricDist K] [ProperSpace K] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

set_option maxHeartbeats 600000 in
theorem cyclic_index {p : ℕ} [Fact p.Prime] (small : ‖(p : K)‖ < 1) :
    (N).range.index = Module.finrank K L := by
  let := spectralNorm.nontriviallyNormedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  have : ProperSpace L := FiniteDimensional.proper K L
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_spectralNorm
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  have sm : ‖(p : L)‖ < 1 := by
    rw [← map_natCast (algebraMap K L)]
    exact (show ‖algebraMap K L (p:K)‖ = ‖(p:K)‖ from spectralNorm_extends _).trans_lt small
  obtain ⟨U,i,inj,op,unit,eq⟩ := regular_units (K := K) sm
  obtain ⟨a,hi⟩ := NormedField.exists_one_lt_norm K
  let b := inc K L (Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans hi)))
  have high : 1 < ‖b.val‖ := hi.trans_eq (spectralNorm_extends (L := L) a).symm
  have fin := includePower_finite i b high op
  apply index_of_regular (includePower i b) (includePower_injective i b high inj unit)
  intro g x z
  have fix : act g b = b := Units.ext (g.commutes a)
  change i (fun y => x (g⁻¹*y)) * b ^ z.toAdd = act g (i x * b ^ z.toAdd)
  rw [map_mul,map_zpow,fix,eq]
  rfl

end
end ACSP.LocalIndex
