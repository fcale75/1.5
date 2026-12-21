import ACSP.AlbertOutsideLevel

/-! # The kernel of the congruence tests outside z is the factor at z -/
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

local notation "H" => MonoidHom.range (Detection.Factor.incl (LocalGroups.factor (groups T nd b) z))
local notation "U" => LocalGroups.Box.level (integralBox T nd b)

theorem away_difference (g h : (L).H) :
    g⁻¹*h ∈ H ↔ ∀ l, ∀ w : Pl, w ≠ z → coord g l w = coord h l w := by
  constructor
  · rintro ⟨u,hu⟩ l w ne
    have eq := (L).disjoint ne u
    rw [hu,map_mul,map_inv,inv_mul_eq_one] at eq
    exact congrArg (fun a => (coordinates T nd b).entries w a l) eq
  intro test
  refine ⟨((L).factor z).proj (g⁻¹*h),?_⟩
  apply RestrictedProduct.ext
  intro w
  change ((L).factor w).proj (((L).factor z).incl (((L).factor z).proj (g⁻¹*h))) = ((L).factor w).proj (g⁻¹*h)
  by_cases ne : w = z
  · subst w
    rw [((L).factor z).left]
  rw [(L).disjoint ne,map_mul,map_inv,eq_comm,inv_mul_eq_one]
  exact ((coordinates T nd b).closed w).injective (funext fun l => test l w ne)

theorem awayTest_saturated (g h : (L).H) (hg : g⁻¹*h ∈ H) (n : ℕ+) :
    g ∈ awayTest T nd b z n ↔ h ∈ awayTest T nd b z n := by
  rw [awayTest_iff,awayTest_iff]
  refine forall_congr' fun l => forall_congr' fun w => forall_congr' fun ne => ?_
  rw [(away_difference T nd b z g h).mp hg l w ne]

theorem awayTest_separates (g : (L).H) :
    (∀ n, g ∈ awayTest T nd b z n) ↔ g ∈ H := by
  have eq := away_difference T nd b z 1 g
  rw [inv_one,one_mul] at eq
  rw [eq]
  constructor
  · intro m l w ne
    exact (sub_eq_zero.mp (IntegralRows.all_divisible w _
      (fun n => (awayTest_iff T nd b z n g).mp (m n) l w ne))).symm
  intro m n
  apply (awayTest_iff T nd b z n g).mpr
  intro l w ne
  rw [m l w ne,sub_self,mul_zero]
  exact zero_mem _


theorem away_closed : IsClosed ((H) : Set (L).H) := by
  have eq : ((H) : Set (L).H) = ⋂ n, awayTest T nd b z n := by
    ext x
    rw [Set.mem_iInter]
    exact (awayTest_separates T nd b z x).symm
  rw [eq]
  exact isClosed_iInter fun n => (awayTest_clopen T nd b z n).isClosed

end Fiber
end
end ACSP.Cayley.Double
