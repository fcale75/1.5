import ACSP.DihedralLevelTest

/-! # The rational intersection of the compact open subgroups in a fixed frame -/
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
local notation "Rᵥ" => completedOrder B v S


open MatrixLevel
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "L" => HeightOneSpectrum (𝓞 ℚ)
variable {G : HeightOneSpectrum (𝓞 ℚ) → Type} [∀ w, Group (G w)]
    (ρ : ∀ w, H.group →* G w)
    (π : ∀ w, G w →* Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) (B.completed w))

include ord in
theorem frame_level
    (agree : ∀ w g, π w (ρ w g) = (localMap B w).mapMatrix (F.matrixRep g))
    (g : H.group) :
    g ∈ F.levelTwo (inclusion S) ↔ ∀ w : L, ρ w g ∈
      subgroup (completedOrder B w S) (halfScalar B w) (π w) (half_twice B w) := by
  have test (u : H.group) : u ∈ F.levelTwo (inclusion S) ↔
      ∀ w : L, congruent (completedOrder B w S) (halfScalar B w) (π w (ρ w u)) := by
    simp only [agree]
    exact local_test B S ord (F.matrixRep u)
  constructor
  · intro h w
    refine ⟨(test g).mp h w,?_⟩
    rw [← map_inv]
    exact (test g⁻¹).mp ((F.levelTwo (inclusion S)).inv_mem h) w
  · exact fun h => (test g).mpr fun w => (h w).1
end Coordinates
end
end ACSP.Hermitian.Orders
