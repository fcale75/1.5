import ACSP.DihedralFrameBox

/-! # At odd primes the integrality of the inverse is automatic -/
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

variable (iso : ∀ x y, H.h (q x) (q y) = (B.opposite.hermitian d).h x y)
local notation "π" => frameAt A q B d v
local notation "Θ" => theta (Dᵥ) m

include iso in
theorem local_inverse (g : Gᵥ) :
    (π) g⁻¹ = (Θ) * ((π) g)ᴴ * (Θ) := by
  have h := (frameAt_image A q B d v iso ((π) g)).mp ⟨g,rfl⟩
  have e := congrArg (fun X => (Θ) * X * (π) g⁻¹) h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ ((π) g),
    ← map_mul,mul_inv_cancel,map_one,Matrix.mul_one,theta_square,Matrix.one_mul] at e
  exact e.symm

include iso in
theorem odd_mem (half : halfScalar B v ∈ Rᵥ) (g : Gᵥ) :
    g ∈ atPlace A q B d v S ord ↔ ∀ i j, (π) g i j ∈ Rᵥ := by
  rw [atPlace_mem,MatrixLevel.odd _ _ (half_twice B v) half,
    MatrixLevel.odd _ _ (half_twice B v) half,local_inverse A q B d v iso]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have u (i j : J) : (Θ) i j ∈ Rᵥ := by
    simp only [theta,Matrix.of_apply]
    split
    · exact (Rᵥ).one_mem
    · exact (Rᵥ).zero_mem
  have a (i j : J) : ((π) g)ᴴ i j ∈ Rᵥ := order_star B v S (h j i)
  exact integral_product (Rᵥ) (integral_product (Rᵥ) u a) u

end Coordinates
end
end ACSP.Hermitian.Orders
