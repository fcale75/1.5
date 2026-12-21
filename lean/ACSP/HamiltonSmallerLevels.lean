import ACSP.WeilSmallerLevel

/-! # One starting level for the Weil representations at all odd places -/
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



variable {ρ : R →* (FiniteIsometries.groups B d).H}

def AllPlacesAt (S : Choices B d) (i : I) (ρ : R →* (L).H)
    (k : Type) [Field k] [CharP k 2] (W : OpenSubgroup (L).H) : Prop :=
  ∃ (le : W ≤ S.level i) (cw : IsCompact (W : Set (L).H)) (dense : DenseRange ρ)
    (_ : Group.FG (lattice ρ W)), ∀ v, S.containsAt i v ρ le cw k dense

set_option maxHeartbeats 1400000 in
theorem Conclusion.smaller (h : Conclusion S i ρ k) (W : OpenSubgroup (L).H) (le : W ≤ S.level i) :
    AllPlacesAt S i ρ k W := by
  obtain ⟨dense,⟨fg,occ⟩,_⟩ := h.ideal
  have cw : IsCompact (W : Set (L).H) := (S.compact_level i).of_isClosed_subset W.isClosed le
  have gen : Generated ρ := ⟨S.level i,S.compact_level i,fg⟩
  have fg' := Generated.fg ρ W cw gen
  exact ⟨le,cw,dense,fg',fun v => S.contains_at_smaller i v ρ le cw dense (occ v)⟩

end HamiltonSplit
end
end ACSP.Arithmetic
