import ACSP.TheoremBExceptionalRank

/-! # Principal congruences on the Albert group outside one finite place

Both the matrix and its inverse are tested in a rational basis.
The principal levels on the rational group use only the coefficients
over F. The integral condition at the omitted place is dropped. -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group Picard.Sim.Away.hausdorff

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I


open Levels Arithmetic.Principal Arithmetic.FiniteIsometries
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => diagonal T nd b



local notation "A" => 𝔸ᶠ[F]
local notation "coord" => FiniteCoordinates.entries (LocalCoordinates.adelic (coordinates T nd b))
variable (z : HeightOneSpectrum (𝓞 F))
set_option maxHeartbeats 2000000

def awayTest (n : ℕ+) : Set (L).H :=
  {g | ∀ l, Affine.outside z * (algebraMap F A (n.val:F)⁻¹ * (coord g l - coord 1 l))
    ∈ FiniteIdeles.integral F}

theorem awayTest_iff (n : ℕ+) (g : (L).H) :
    g ∈ awayTest T nd b z n ↔ ∀ l, ∀ w : Pl, w ≠ z →
      algebraMap F (w.adicCompletion F) (n.val:F)⁻¹ * (coord g l w - coord 1 l w)
        ∈ w.adicCompletionIntegers F := by
  classical
  have eq (w : Pl) (x : A) :
      (Affine.outside z * x) w = (if w = z then 0 else 1) * x w := rfl
  constructor
  · intro h l w ne
    have e := h l w
    rw [eq,ite_eq_right ne,one_mul] at e
    exact e
  intro h l w
  rw [eq]
  split
  · rw [zero_mul]; exact zero_mem _
  next ne => rw [one_mul]; exact h l w ne

theorem awayTest_clopen (n : ℕ+) :
    IsClopen (awayTest T nd b z n) := by
  have c : Continuous (coord) := (coordinates T nd b).adelic.closed.continuous
  have cl : IsClopen (FiniteIdeles.integral F : Set A) :=
    ⟨(FiniteIdeles.compact_integral F).isClosed,FiniteIdeles.open_integral F⟩
  have eq : awayTest T nd b z n = ⋂ l : Idx,
      {g | Affine.outside z * (algebraMap F A (n.val:F)⁻¹ * (coord g l - coord 1 l))
        ∈ FiniteIdeles.integral F} := by ext; rw [Set.mem_iInter]; rfl
  rw [eq]
  exact isClopen_iInter_of_finite fun l => cl.preimage
    (continuous_const.mul (continuous_const.mul (((continuous_apply l).comp c).sub continuous_const)))

def outsideLevel (n : ℕ+) : Set (automorphisms (weights d) S) :=
  {g | ∀ l : Bool × I × I, ∀ w : Pl, w ≠ z →
    algebraMap F (w.adicCompletion F) ((n.val:F)⁻¹ *
      (coefficient b g l - coefficient b 1 l)) ∈ w.adicCompletionIntegers F}

theorem outsideLevel_eq (n : ℕ+) :
    outsideLevel b z n = (δ) ⁻¹' awayTest T nd b z n := by
  have e (g : Γ) (l : Idx) (w : Pl) :
      coord ((δ) g) l w = algebraMap F (w.adicCompletion F) (coefficient b g l) :=
    local_entry T nd b w g l
  ext g
  rw [Set.mem_preimage,awayTest_iff,← map_one (δ)]
  change (∀ l : Idx, ∀ w : Pl, w ≠ z → algebraMap F (w.adicCompletion F)
    ((n.val:F)⁻¹ * (coefficient b g l - coefficient b 1 l)) ∈ w.adicCompletionIntegers F) ↔
    ∀ l : Idx, ∀ w : Pl, w ≠ z → algebraMap F (w.adicCompletion F) (n.val:F)⁻¹ *
      (coord ((δ) g) l w - coord ((δ) 1) l w) ∈ w.adicCompletionIntegers F
  simp only [e,map_sub,map_mul]

end Fiber
end
end ACSP.Cayley.Double
