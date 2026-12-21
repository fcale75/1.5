import ACSP.HamiltonCentralChart
import ACSP.HamiltonPullbacks

/-! # Both partial inversions preserve the odd lattices -/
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

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {X : Type} [AddCommGroup X]
variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

local notation "Λ" => fun v : OddPlace F => Sp.Parameter.lattice (I := I) (ringAt v)
open scoped Classical

namespace Choices
variable (S : Choices B d)


theorem point_clear (i : I) : S.Clears (reflection B d i) 1 := by
  intro v j l
  rw [OddIndex.n_one,one_smul]
  have a := S.reflection_odd i v
  rw [S.at_odd] at a
  exact a j l

omit [CharZero D] in
theorem central_clear : S.Clears ((ρ) (inversion B d)) 1 := by
  intro v j l
  let y := fun _ : I => (-1 : (FieldAt v)ˣ)
  have aux : (S.place v).factor.proj ((ρ) (inversion B d)) = levi (gramMatrix y) := by
    apply (S.place v).chart.injective
    change (S.place v).chart ((S.place v).chart.symm _) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ((S.split v).central_chart d (S.scale v.val)).symm
  rw [OddIndex.n_one,one_smul,aux]
  change (fromBlocks (gramMatrix y).val 0 0 (gramMatrix y).invᵀ) j l ∈ ringAt v
  cases j <;> cases l <;>
    simp [gramMatrix,y,diagonal_apply] <;> split <;> simp

theorem first_clear (i : I) : S.Clears ((ρ) (inversion B d * B.pointAt d i)) 1 := by
  rw [map_mul]
  simpa only [one_mul] using S.clear_mul S.central_clear (S.point_clear i)

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic

