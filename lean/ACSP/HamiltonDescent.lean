import ACSP.HamiltonOddTower
import ACSP.OddDeckDescent

/-! # Integral translations recover the initial space in the Hamilton case -/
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

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

attribute [local instance] OddPlace.prime_fact
variable [CharP k 2] [IsAlgClosed k] {J : Type} [Preorder J] [IsDirectedOrder J]

namespace Isogenies
variable (G : Isogenies A S i J)

local notation "Λ" => fun v : OddPlace F => Sp.Parameter.lattice (I := I) (ringAt v)

omit [IsDirectedOrder J] in
theorem integral_pairing : G.tower.integralPairing (Λ) := by
  intro j v w x y hx hy
  by_cases eq : v = w
  · subst w
    have h := G.commutator v j x y
    dsimp only at h
    rw [G.normalized,← OddPlace.adjusted_apply,
      (v.adjusted_dual k G.exponent (G.unit v)).integral _ (integral_form v _ _ hy hx)] at h
    exact h
  exact G.apart w v eq j x y

abbrev Descent (o : J) := G.tower.Descent (Λ) o

theorem initial_eq {o : J} (h : G.Descent o) :
    G.operators.initial = (G.tower.level o).space := by
  ext z
  exact ⟨fun hz => h.mem G.integral_pairing hz,h.fixed⟩

end Isogenies
end HamiltonSplit
end
end ACSP.Arithmetic

