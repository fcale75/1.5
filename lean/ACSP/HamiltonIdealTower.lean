import ACSP.WeilChangeTower
import ACSP.WeilIdealLevels
import ACSP.HamiltonIntegralModels

/-! # Theorem A at the powers of every odd maximal ideal

The same compact open works at every odd prime, including primes
ramified over the rational residue characteristic. The identification
of the local group may depend on the additive character. -/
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

def IdealConclusion (S : Choices B d) (i : I) (ρ : R →* (L).H)
    (k : Type) [Field k] [CharP k 2] : Prop :=
  ∃ dense : DenseRange ρ,
    (∃ _ : Group.FG (lattice ρ (S.level i)),
      ∀ v, S.containsWeilAlong i v ρ (S.idealTower i v).levels k dense) ∧
    ∀ (W : OpenSubgroup (L).H) (cw : IsCompact (W : Set (L).H)),
      Infinite (Ab (congruence ρ W cw).ker) ∧ Infinite (congruence ρ W cw).ker

theorem Conclusion.ideal (h : Conclusion S i ρ k) : IdealConclusion S i ρ k := by
  obtain ⟨dense,⟨fg,occ⟩,inf⟩ := h
  exact ⟨dense,⟨fg,fun v => S.change_tower i v ρ dense (S.idealTower i v).levels (occ v)⟩,inf⟩

open scoped Classical
theorem Conclusion.ideal_and_models (α : R ≃* (B.hermitian d).group)
    (h : Conclusion S i ((δ).comp α.toMonoidHom) k) :
    IdealConclusion S i ((δ).comp α.toMonoidHom) k ∧
      Principal.ModelInfinite ((IntegralRows.standardModel B I d).transport α) :=
  ⟨h.ideal,h.integral_models α⟩

end HamiltonSplit
end
end ACSP.Arithmetic
