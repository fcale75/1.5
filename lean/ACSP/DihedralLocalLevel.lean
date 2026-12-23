import ACSP.DihedralFrameAt
import ACSP.DihedralFrameLevel
import ACSP.DihedralMoveIntegral

/-! # The frame level at a finite place -/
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
    (d : (Fin 3 ⊕ Fin m) → ℚˣ)
open NumberField IsDedekindDomain Topology FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "ι" => Coordinates.scalarMap v
local notation "loc" => B.toLocal (ι)
local notation "T" => factors B.opposite d
local notation "Gᵥ" => points B.opposite d v
local notation "Bᵥ" => B.opposite.localModel (ι)
local notation "dᵥ" => localDiagonal d (ι)
local notation "Dᵥ" => B.completed v

namespace Coordinates
open Filter
variable (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
local notation "Rᵥ" => completedOrder B v S
local notation "Pl" => HeightOneSpectrum (𝓞 ℚ)
local notation "Γ" => groups B.opposite d

def atPlace (ord : IsOrder S.toSubalgebra) : OpenSubgroup (Gᵥ) :=
  MatrixLevel.level (Rᵥ) (halfScalar B v) (frameAt A q B d v)
    (half_twice B v) (order_open B v S ord) (frameAt_closed A q B d v).continuous

theorem atPlace_compact :
    IsCompact (atPlace A q B d v S ord : Set (Gᵥ)) :=
  isCompact_iff_compactSpace.mpr (MatrixLevel.compact (Rᵥ) (halfScalar B v)
    (frameAt A q B d v) (order_open B v S ord) (order_compact B v S ord)
    (frameAt_closed A q B d v) (half_twice B v))

theorem atPlace_mem (g : Gᵥ) :
    g ∈ atPlace A q B d v S ord ↔
      MatrixLevel.congruent (Rᵥ) (halfScalar B v) (frameAt A q B d v g) ∧
      MatrixLevel.congruent (Rᵥ) (halfScalar B v) (frameAt A q B d v g⁻¹) := Iff.rfl

include ord in
theorem entry_eventual {I : Type} [Fintype I] [DecidableEq I] (X : Matrix I I D) :
    ∀ᶠ w : Pl in cofinite, ∀ i j, (localMap B w).mapMatrix X i j ∈ completedOrder B w S := by
  have h : ∀ᶠ w : Pl in cofinite, ∀ i j, integralCoefficients B w (localMap B w (X i j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => integral_rational B _
  filter_upwards [h,order_eventual B S ord] with w hw eq
  intro i j
  change localMap B w (X i j) ∈ (completedOrder B w S : Set (B.completed w))
  rw [eq]
  exact hw i j

end Coordinates
end
end ACSP.Hermitian.Orders
