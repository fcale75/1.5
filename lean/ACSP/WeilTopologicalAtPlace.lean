import ACSP.WeilDoubleAtPlace
import ACSP.WeilCoveringMap

/-! At an odd place the covariant representation in characteristic
two comes from a smooth characteristic-zero representation of a
nonsplit topological double cover. -/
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

namespace Choices
set_option maxHeartbeats 1800000
local notation "P" => FieldAt v

open IsLocalRing
local notation "E₂" => PadicAlgCl 2
local notation "O" => Hecke.integers (E₂)
local notation "k₂" => ResidueField (O)
attribute [local instance] TheoremA.residualTwo TheoremA.residualClosed TheoremA.residualAlgebra

include i

theorem topological_realization (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))) (nt : ∃ x, χ (.ofAdd x) ≠ 1)
    (ω : GroupSp I P →* Test k₂ I P ≃ₗ[k₂] Test k₂ I P)
    (cov : Covariant (reduce_lc (algebraMap (O) k₂) lc) ω) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (q : G →* GroupSp I P)
      (π : G →* Test (E₂) I P ≃ₗ[E₂] Test (E₂) I P)
      (ε : G) (σ : G →* LatticeTest (O) (I → P) ≃ₗ[O] LatticeTest (O) (I → P)),
      Group.IsPerfect G ∧ IsTopologicalGroup G ∧ T2Space G ∧
      ACSP.Cover.DoubleCover q ε ∧ IsCoveringMap q ∧
      (∀ f, IsLocallyConstant (fun g => π g f)) ∧ WeilDouble lc q π ε ∧ IntegralAction lc q σ ∧
      (∀ b f, residueMap (O) (E₂) _ (σ b f) = π b (residueMap (O) (E₂) _ f)) ∧
      ∀ b f, ω (q b) (residueMap (O) k₂ _ f) = residueMap (O) k₂ _ (σ b f) := by
  obtain ⟨H,inst,q,π,ε,σ,perf,d,act,integ,red⟩ := double_realization i v χ lc nt ω cov
  obtain ⟨τ,top,c,sm⟩ := d.topology lc i («O» := ringAt v)
    (fun x => show Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1 from Valued.toNormedField.norm_le_one_iff.symm)
    (Valued.isOpen_integer _) (half v.val v.property)
    (LocalHamilton.odd_squares v.val v.property)
    (reduce_ne (residue (O)) v.decay (v.nonzero k₂) lc nt)
  exact ⟨H,inst,τ,q,π,ε,σ,perf,top,d.hausdorff lc c.continuous sm,c,
    d.covering lc c sm,sm,d,act,integ,red⟩

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
