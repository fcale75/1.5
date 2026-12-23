import ACSP.DihedralFrameCompletion
import ACSP.DihedralAdelicFrame
import ACSP.DihedralSignatureArithmetic
import ACSP.DihedralAuxiliaryChart

/-! # The compact level and the full integral action at the split auxiliary prime -/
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
variable {r : ℕ} (U : AuxiliaryOrder D r) [Fact U.p.Prime]
local notation "w₀" => place (algebraMap ℚ ℚ_[U.p])
local notation "X₀" => awayRing B (w₀) m

theorem auxiliary_action (hd : B.definite) (T₀ : U.IntegralSplit)
    (Z : SplitChart B (w₀) U.p)
    (agree : ∀ x : U.S, scalarMatrix U.p (T₀.matrix x) = Z.rational x) :
    ∃ (W : OpenSubgroup (Γ).H) (cw : IsCompact (W : Set (Γ).H))
      (eq : A.levelTwo (inclusion U.S) = Arithmetic.lattice (τ) W)
      (C : U.LatticeAction A T₀ (latticeProjection cw (MulEquiv.subgroupCongr eq)) X₀),
      C.fullAtPrime := by
  obtain ⟨z,iso,rat,eq⟩ := adelic_frame A B s law size U.S U.maximal.1
  have dense : DenseRange (τ) := by
    let alg := (inferInstance : Algebra ℚ Dᵐᵒᵖ)
    have cz : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap ℚ Dᵐᵒᵖ).injective).mp inferInstance
    exact (@signature_arithmetic ℚ Dᵐᵒᵖ V _ _ _ _ alg cz _ _ _ B.opposite H _ _ _ s law m size _ hd).1
  have half := half_auxiliary B U.S U.maximal.1 (lt_trans (by decide : 2 < 3) U.large)
  exact ⟨_,(frameBox A z B (d) U.S U.maximal.1).level_compact,eq,
    complete_frame A z B (d) (w₀) iso T₀ Z agree dense rat eq half⟩

end Coordinates
end
end ACSP.Hermitian.Orders
