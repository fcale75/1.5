import ACSP.DihedralBlockImage
import ACSP.DihedralBoxComponents
import ACSP.DihedralSingleFactor
import ACSP.DihedralLatticeEquiv
import ACSP.LatticeTower

/-! # The product of the quaternion matrix rings away from the auxiliary prime -/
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

abbrev awayRing (m : ℕ) :=
  ∀ w : {w : Pl // w ≠ v}, Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) (B.completed w.val)

def awayMap (m : ℕ) (S : StarSubalgebra ℤ D) :
    Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) S →+* awayRing B v m :=
  RingHom.pi fun w => (localMap B w.val).mapMatrix.comp (inclusion S).inc.mapMatrix

theorem away_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun x : awayRing B v m => n • x) := by
  intro x y h
  funext w
  apply Matrix.ext
  intro i j
  have ne : (n : w.val.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply smul_right_injective (B.completed w.val) ne
  dsimp only
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  exact congrArg (fun z : awayRing B v m => z w i j) h

open Arithmetic.Dihedral
theorem projection_properties {R G Δ : Type} [Group R] [Group Δ] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    {σ : R →* G} {W : OpenSubgroup G} (cw : IsCompact (W : Set G))
    (dense : DenseRange σ) (e : Δ ≃* Arithmetic.lattice σ W) :
    Continuous (latticeProjection cw e) ∧ Function.Surjective (latticeProjection cw e) :=
  ⟨(congruence_continuous σ W cw).comp (completedEquiv e).continuous,
    (congruence_onto σ W cw dense).comp (completedEquiv e).surjective⟩

end Coordinates
end
end ACSP.Hermitian.Orders
