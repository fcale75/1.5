import ACSP.DihedralOrderCoordinates

/-! # Compact open completed orders and their intersection with rational points -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates

variable (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)

def completedOrder : Subring (Dᵥ) :=
  (S.toSubalgebra.toSubring.map (localMap B v)).topologicalClosure

local notation "Rᵥ" => completedOrder B v S

theorem order_eq : (Rᵥ : Set (Dᵥ)) = closure (localMap B v '' (S : Set D)) := rfl

theorem local_mem {x : D} (h : x ∈ S) : localMap B v x ∈ Rᵥ :=
  subset_closure (show localMap B v x ∈ localMap B v '' (S : Set D) from ⟨x,h,rfl⟩)

theorem closed : IsClosed (Rᵥ : Set (Dᵥ)) := isClosed_closure

include ord in
theorem order_compact : IsCompact (Rᵥ : Set (Dᵥ)) := by
  have := order_lattice S.toSubalgebra ord
  obtain ⟨b⟩ := order_basis B S.toSubalgebra ord
  rw [show (Rᵥ : Set (Dᵥ)) = _ from order_closure B v (L := S.toSubalgebra.toSubmodule) b,
    Homeomorph.isCompact_preimage]
  exact LocalIsometry.vectors_compact _ (isCompact_iff_compactSpace.mpr
    (FiniteIdeles.local_compact v))

include ord in
theorem order_open : IsOpen (Rᵥ : Set (Dᵥ)) := by
  have := order_lattice S.toSubalgebra ord
  obtain ⟨b⟩ := order_basis B S.toSubalgebra ord
  rw [show (Rᵥ : Set (Dᵥ)) = _ from order_closure B v (L := S.toSubalgebra.toSubmodule) b]
  exact (LocalIsometry.vectors_open _ (Valued.isOpen_integer _)).preimage
    (Homeomorph.continuous _)

include ord in
theorem order_local_global (x : D) :
    x ∈ S ↔ ∀ w : HeightOneSpectrum (𝓞 ℚ), localMap B w x ∈ completedOrder B w S := by
  refine ⟨fun h w => local_mem B w S h,fun h => ?_⟩
  have := order_lattice S.toSubalgebra ord
  obtain ⟨b⟩ := order_basis B S.toSubalgebra ord
  apply (member (L := S.toSubalgebra.toSubmodule) b x).mpr
  intro i
  apply (integer_test _).mpr
  intro w
  have m := h w
  change localMap B w x ∈ closure (localMap B w '' (S.toSubalgebra.toSubmodule : Set D)) at m
  rw [order_closure B w (L := S.toSubalgebra.toSubmodule) b, Set.mem_preimage, rational] at m
  exact m i

end Coordinates
end
end ACSP.Hermitian.Orders
