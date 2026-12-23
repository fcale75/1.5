import ACSP.WeilBothAtLevel

/-! The same level works at all odd places, also when the starting
compact open has conditions coupling different primes. -/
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

open Kernel OddTower Weil Weil.LatticeTest
open scoped TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    (S : Choices B d) (i : I) (v : OddPlace F) (ρ : R →* (FiniteIsometries.groups B d).H)


open IsLocalRing
local notation "E₂" => PadicAlgCl 2
local notation "O" => Hecke.integers (E₂)
local notation "k₂" => ResidueField (O)
attribute [local instance] TheoremA.residualTwo TheoremA.residualClosed TheoremA.residualAlgebra




open Choices
set_option maxHeartbeats 1300000

def allClassicalAt (W : OpenSubgroup (L).H) : Prop :=
  ∃ (le : W ≤ S.level i) (cw : IsCompact (W : Set (L).H)) (dense : DenseRange ρ)
    (_ : Group.FG (lattice ρ W)), ∀ v,
    S.containsBothAt i v ρ (algebraMap (O) k₂) (classicalLift (I := I) v) le cw dense

theorem AllPlacesAt.classical {W : OpenSubgroup (L).H}
    (h : AllPlacesAt S i ρ k₂ W) : allClassicalAt S i ρ W := by
  obtain ⟨le,cw,dense,fg,all⟩ := h
  refine ⟨le,cw,dense,fg,fun w => ?_⟩
  exact Choices.containsAt.both S i w ρ le cw dense (algebraMap (O) k₂)
    (classicalLift (I := I) w) (reduce_classical w) (all w)

end HamiltonSplit
end
end ACSP.Arithmetic
