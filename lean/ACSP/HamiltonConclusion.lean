import ACSP.TowerWeil
import ACSP.KernelAllLevels

/-!
# The conclusion of Theorem A at an arbitrary rational model

One compact open subgroup works for every odd place. Infinitude
of the abelianized congruence kernel then holds at every level.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d


open Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    {S : Choices B d} {i : I}
local notation "δ" => FiniteIsometries.diagonal B d

def Conclusion (S : Choices B d) (i : I) (ρ : R →* (L).H) (k : Type) [Field k] [CharP k 2] : Prop :=
  ∃ dense : DenseRange ρ,
    (∃ _ : Group.FG (lattice ρ (S.level i)), ∀ w, S.containsWeil i w ρ k dense) ∧
    ∀ (W : OpenSubgroup (L).H) (cw : IsCompact (W : Set (L).H)),
      Infinite (Ab (congruence ρ W cw).ker) ∧ Infinite (congruence ρ W cw).ker

set_option maxHeartbeats 1800000 in
theorem in_coordinates (α : R ≃* (B.hermitian d).group)
    [Group.FG (lattice δ (S.level i))] (dense : DenseRange δ)
    (occ : ∀ w, S.occurrence i w k dense)
    (inf : Infinite (Ab (congruence δ (S.level i) (S.compact_level i)).ker)) :
    Conclusion S i ((δ).comp α.toMonoidHom) k := by
  let ρ := (δ).comp α.toMonoidHom
  have dρ : DenseRange ρ := change_dense δ α dense
  have fg : Group.FG (lattice ρ (S.level i)) := change_lattice_fg α
  refine ⟨dρ,⟨fg,fun w => ?_⟩,?_⟩
  · apply S.contains_of_occurs i w ρ dρ
    exact Occurs.coordinates α (occ w)
  intro W cw
  let j := (change_kernel δ (S.level i) (S.compact_level i) α).some
  exact infinite_at_levels ρ (S.level i) W (S.compact_level i) cw dρ
    (Infinite.of_injective (abEquiv j).symm (abEquiv j).symm.injective)

end HamiltonSplit
end
end ACSP.Arithmetic
