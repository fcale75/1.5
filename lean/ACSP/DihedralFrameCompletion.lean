import ACSP.DihedralFrameProduct

/-! # The action of the auxiliary arithmetic lattice after completion -/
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

variable (iso : ∀ x y, H.h (q x) (q y) = (B.opposite.hermitian d).h x y)
local notation "π" => frameAt A q B d v
local notation "Θ" => theta (Dᵥ) m

variable {r : ℕ} {U : AuxiliaryOrder D r} [Fact U.p.Prime]
    (T : AuxiliaryOrder.IntegralSplit U) (Z : SplitChart B v U.p)
    (agree : ∀ x : U.S, scalarMatrix U.p (T.matrix x) = Z.rational x)
local notation "M" => Matrix (Fin 2) (Fin 2) ℤ_[U.p]
local notation "L" => atPlace A q B d v U.S (And.left U.maximal)
local notation "j₀" => RingHom.mapMatrix (blockMap Z) (m := Fin 3 ⊕ Fin m)

open Arithmetic.Dihedral
local notation "W₀" => frameBox A q B d U.S (And.left U.maximal)
local notation "W" => LocalGroups.Box.level (W₀)
local notation "Δ" => A.levelTwo (inclusion U.S)
local notation "blk" => Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) (M)
local notation "z₀" => atBlocks A q B d v T Z agree
set_option maxHeartbeats 1100000

variable {σ : H.group →* (groups B.opposite d).H}
    (dense : DenseRange σ)
    (rat : ∀ w g, frameAt A q B d w (σ g w) = (localMap B w).mapMatrix (A.matrixRep g))
    (leq : A.levelTwo (inclusion U.S) =
      Arithmetic.lattice σ (frameBox A q B d U.S U.maximal.1).level)
local notation "cp" => LocalGroups.Box.level_compact (W₀)
local notation "f₀" => latticeProjection (cp) (MulEquiv.subgroupCongr leq)

include rat in
theorem projected_rational (g : Δ) :
    onLevel A q B d v T Z agree ((f₀) (Levels.inclusion (Δ) g)) =
      ((awayMap B v m U.S).prod T.matrix.mapMatrix) (A.integralRep (inclusion U.S) g) := by
  apply onLevel_rational A q B d v T Z agree
  intro w
  rw [latticeProjection_apply,A.rep_map]
  exact rat w g.val

include iso agree dense rat in
theorem complete_frame (half : halfScalar B v ∈ completedOrder B v U.S) :
    ∃ C : AuxiliaryOrder.LatticeAction U A T (f₀) (awayRing B v m), C.fullAtPrime := by
  have pr := projection_properties (cp) dense (MulEquiv.subgroupCongr leq)
  refine ⟨{
    cont := pr.1
    onto := pr.2
    away := awayMap B v m U.S
    torsionFree := away_injective B v U.p U.prime.pos
    mat := onLevel A q B d v T Z agree
    inj := onLevel_injective A q B d v T Z agree
    continuous := onLevel_continuous A q B d v T Z agree
    rational := projected_rational A q B d v T Z agree rat leq
  },?_⟩
  exact onLevel_full A q B d v iso T Z agree half

end Coordinates
end
end ACSP.Hermitian.Orders
