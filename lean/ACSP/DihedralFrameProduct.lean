import ACSP.DihedralAwayRing

/-! # Faithfulness on the compact open level and its image at the auxiliary prime -/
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

def onLevel (agree : ∀ x : U.S, scalarMatrix U.p (T.matrix x) = Z.rational x) :
    (W).toSubgroup →* awayRing B v m × (blk) :=
  (W₀).combine v (frameAt A q B d) (atBlocks A q B d v T Z agree)

theorem onLevel_injective : Function.Injective (onLevel A q B d v T Z agree) :=
  (W₀).combine_injective v (frameAt A q B d) (z₀)
    (fun w => (frameAt_closed A q B d w).injective) (atBlocks_injective A q B d v T Z agree)

theorem onLevel_continuous : Continuous (onLevel A q B d v T Z agree) :=
  (W₀).combine_continuous v (frameAt A q B d) (z₀)
    (fun w => (frameAt_closed A q B d w).continuous) (atBlocks_continuous A q B d v T Z agree)

open Form.UnitPair
include iso in
theorem onLevel_full (half : halfScalar B v ∈ completedOrder B v U.S)
    (X : blk) (hx : ∀ i j, ∑ l, (X l i).adjugate * X (swap m l) j =
      if swap m i = j then 1 else 0) :
    (1,X) ∈ Set.range (onLevel A q B d v T Z agree) :=
  (W₀).combine_range v (frameAt A q B d) (z₀)
    (atBlocks_full A q B d v iso T Z agree half X hx)

theorem onLevel_rational (g : (W).toSubgroup) (X : Matrix (J) (J) U.S)
    (h : ∀ w, frameAt A q B d w (g.val w) =
      (localMap B w).mapMatrix ((inclusion U.S).inc.mapMatrix X)) :
    onLevel A q B d v T Z agree g =
      ((awayMap B v m U.S).prod T.matrix.mapMatrix) X :=
  Prod.ext (funext fun w => h w.val)
    (atBlocks_rational A q B d v T Z agree ((W₀).component v g) X (h v))

end Coordinates
end
end ACSP.Hermitian.Orders
