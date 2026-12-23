import ACSP.DihedralRecoverBlocks

/-! # The local action written in integral blocks -/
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

set_option maxHeartbeats 700000
include agree in
theorem into_blocks (g : (L).toSubgroup) : ∃ X, (j₀).toMonoidHom X = ((π).comp (L).toSubgroup.subtype) g := by
  have h := MatrixLevel.integral _ _ (half_twice B v)
    ((atPlace_mem A q B d v U.S U.maximal.1 g.val).mp g.property).1
  choose f hf using fun i j => (block_range T Z agree _).mp (h i j)
  exact ⟨Matrix.of f,Matrix.ext hf⟩

def atBlocks (agree : ∀ x : U.S, scalarMatrix U.p (T.matrix x) = Z.rational x) :
    (L).toSubgroup →* Matrix (J) (J) M :=
  recover (j₀).toMonoidHom ((π).comp (L).toSubgroup.subtype)
    (block_embedding (I := J) Z).injective (into_blocks A q B d v T Z agree)

theorem atBlocks_spec (g : (L).toSubgroup) :
    (j₀) (atBlocks A q B d v T Z agree g) = (π) g.val :=
  recover_spec (j₀).toMonoidHom ((π).comp (L).toSubgroup.subtype)
    (block_embedding (I := J) Z).injective (into_blocks A q B d v T Z agree) g

theorem atBlocks_continuous : Continuous (atBlocks A q B d v T Z agree) :=
  recover_continuous (j₀).toMonoidHom ((π).comp (L).toSubgroup.subtype)
    (block_embedding (I := J) Z).injective (into_blocks A q B d v T Z agree)
    (block_embedding (I := J) Z).toIsEmbedding
    ((frameAt_closed A q B d v).continuous.comp continuous_subtype_val)

theorem atBlocks_injective : Function.Injective (atBlocks A q B d v T Z agree) :=
  recover_injective (j₀).toMonoidHom ((π).comp (L).toSubgroup.subtype)
    (block_embedding (I := J) Z).injective (into_blocks A q B d v T Z agree)
    ((frameAt_closed A q B d v).injective.comp Subtype.val_injective)

end Coordinates
end
end ACSP.Hermitian.Orders
