import ACSP.DihedralFrameBox
import ACSP.OddIsometryForm

/-! # The adelic level cuts out precisely the desired rational subgroup -/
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


theorem adelic_frame :
    ∃ z : ((J) → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] V,
      (∀ x y, H.h (z x) (z y) = (B.opposite.hermitian (d)).h x y) ∧
      (∀ w : Pl, ∀ g, frameAt A z B (d) w ((τ) g w) =
        (localMap B w).mapMatrix (A.matrixRep g)) ∧
      A.levelTwo (inclusion S) = Arithmetic.lattice (τ) (frameBox A z B (d) S ord).level := by
  obtain ⟨z,_,iso,act⟩ := s.coordinates_spec law size
  let ρ (w : Pl) := ((T).loc w).comp (s.coordinates law size).symm.toMonoidHom
  have eq (w : Pl) (g : H.group) :
      frameAt A z B (d) w (ρ w g) = (localMap B w).mapMatrix (A.matrixRep g) := by
    apply frameAt_rational A z B (d) w g ((s.coordinates law size).symm g)
    intro x
    have e := act ((s.coordinates law size).symm g) x
    rw [MulEquiv.apply_symm_apply] at e
    exact e
  refine ⟨z,iso,eq,?_⟩
  apply Subgroup.ext
  intro g
  exact frame_level B S ord A ρ (frameAt A z B (d)) eq g

end Coordinates
end
end ACSP.Hermitian.Orders
