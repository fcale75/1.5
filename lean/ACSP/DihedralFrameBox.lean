import ACSP.DihedralLocalLevel
import ACSP.AdelicBox

/-! # The level of the two reflections as a compact open subgroup of the finite adelic group -/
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

include ord in
theorem frame_eventual :
    ∀ᶠ w : Pl in cofinite, ∀ g : points B.opposite d w,
      MatrixLevel.congruent (completedOrder B w S) (halfScalar B w) (frameAt A q B d w g)
        ↔ (T).integral w g := by
  filter_upwards [entry_eventual B S ord (transition A q).val,
    entry_eventual B S ord (transition A q).inv,half_eventual B S ord,
    order_eventual B S ord] with w a b u eq
  intro g
  rw [MatrixLevel.odd _ _ (half_twice B w) u]
  refine (moved_integral (B.opposite.localModel (scalarMap w)) (localDiagonal d (scalarMap w))
    (completedOrder B w S) (transitionAt A q B w) (fun _ h => order_star B w S h) a b g).trans ?_
  change (∀ i j, rows g i j ∈ (completedOrder B w S : Set (B.completed w))) ↔ _
  rw [eq]
  rfl

theorem standard_eventual :
    ∀ᶠ w : Pl in cofinite, atPlace A q B d w S ord = (Γ).K w := by
  filter_upwards [frame_eventual A q B d S ord, FiniteIsometries.standard B.opposite d]
    with w hw std
  apply OpenSubgroup.ext
  intro g
  exact (atPlace_mem A q B d w S ord g).trans
    ((and_congr (hw g) (hw g⁻¹)).trans (std g).symm)

def frameBox (ord : IsOrder S.toSubalgebra) : LocalGroups.Box (Γ) where
  U w := atPlace A q B d w S ord
  compact w := atPlace_compact A q B d w S ord
  equal := standard_eventual A q B d S ord

end Coordinates
end
end ACSP.Hermitian.Orders
