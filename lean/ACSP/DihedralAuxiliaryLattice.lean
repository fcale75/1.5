import ACSP.DihedralAuxiliaryAction

/-! # Arbitrarily large auxiliary primes for the reflection construction -/
namespace ACSP.Hermitian.Orders
open MulOpposite Matrix Module Arithmetic LocalIsometry QuaternionModel
open scoped Matrix
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v₀" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable (q : ((Fin 3 ⊕ Fin m) → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] V)

open Form.UnitPair.Frame
variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
    [FiniteDimensional Dᵐᵒᵖ V] {t : V} {b : ℚ}
    (s : Signature H (algebraMap ℚ ℝ) t b)
    (law : B.opposite.NormTheorem) (size : 3 + m = finrank Dᵐᵒᵖ V)
local notation "d" => s.diagonal m
local notation "τ" => isometryDiagonal s law size
open NumberField IsDedekindDomain Topology FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "ι" => Coordinates.scalarMap v
local notation "loc" => B.toLocal (ι)
local notation "T" => factors B.opposite (d)
local notation "Gᵥ" => points B.opposite (d) v
local notation "Bᵥ" => B.opposite.localModel (ι)
local notation "dᵥ" => localDiagonal (d) (ι)
local notation "Dᵥ" => B.completed v

namespace Coordinates
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
set_option maxHeartbeats 1100000
open Filter
variable (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
local notation "Rᵥ" => completedOrder B v S
local notation "Pl" => HeightOneSpectrum (𝓞 ℚ)
local notation "Γ" => groups B.opposite (d)

open Arithmetic.Dihedral Auxiliary.EmbeddingPrime

theorem auxiliary_lattice {r : ℕ} [Fact r.Prime] [Fact (2 < r)]
    (hd : B.definite) (ram : ∀ w : Pl, B.divisionAt w → (r : 𝓞 ℚ) ∈ w.asIdeal)
    (bound : ℕ) :
    ∃ U : AuxiliaryOrder D r, bound < U.p ∧
      letI : Fact U.p.Prime := ⟨U.prime⟩
      ∃ (T₀ : U.IntegralSplit) (W : OpenSubgroup (Γ).H) (cw : IsCompact (W : Set (Γ).H))
        (eq : A.levelTwo (inclusion U.S) = Arithmetic.lattice (τ) W)
        (C : U.LatticeAction A T₀ (latticeProjection cw (MulEquiv.subgroupCongr eq))
          (awayRing B (place (algebraMap ℚ ℚ_[U.p])) m)), C.fullAtPrime := by
  obtain ⟨U,large,data⟩ := auxiliary_chart B hd ram bound
  let : Fact U.p.Prime := ⟨U.prime⟩
  obtain ⟨T₀,Z,agree⟩ := data
  exact ⟨U,large,T₀,auxiliary_action A B s law size U hd T₀ Z agree⟩

end Coordinates
end
end ACSP.Hermitian.Orders
