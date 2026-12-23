import ACSP.DihedralIntegralAction

/-! # Every integral block matrix preserving the pairing occurs at the chosen odd prime -/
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

open Form.UnitPair
set_option maxHeartbeats 800000
include iso in
theorem atBlocks_full (half : halfScalar B v ∈ completedOrder B v U.S)
    (X : Matrix (J) (J) M)
    (hx : ∀ i j, ∑ l, (X l i).adjugate * X (swap m l) j =
      if swap m i = j then 1 else 0) :
    X ∈ Set.range (atBlocks A q B d v T Z agree) := by
  have form : ((j₀) X)ᴴ * (Θ) * (j₀) X = (Θ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [theta_mul]
    simp only [conjTranspose_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
      block_adjugate,← map_mul,← map_sum,hx,theta,of_apply,apply_ite (blockMap Z),map_one,map_zero]
  obtain ⟨g,hg⟩ := (frameAt_image A q B d v iso _).mpr form
  have member : g ∈ L := by
    rw [odd_mem A q B d v U.S U.maximal.1 iso half,hg]
    exact fun i j => (block_range T Z agree _).mpr ⟨X i j,rfl⟩
  refine ⟨⟨g,member⟩,(block_embedding (I := J) Z).injective ?_⟩
  exact (atBlocks_spec A q B d v T Z agree ⟨g,member⟩).trans hg

theorem atBlocks_rational (g : (L).toSubgroup) (X : Matrix (J) (J) U.S)
    (h : (π) g.val = (localMap B v).mapMatrix ((inclusion U.S).inc.mapMatrix X)) :
    atBlocks A q B d v T Z agree g = T.matrix.mapMatrix X := by
  apply (block_embedding (I := J) Z).injective
  rw [atBlocks_spec,h]
  exact Matrix.ext fun i j => (block_rational T Z agree (X i j)).symm

end Coordinates
end
end ACSP.Hermitian.Orders
