import ACSP.AwayBoxProjection
import ACSP.AlbertAwaySupport

/-! # The rational S-arithmetic lattice and the kernel of the map of completions -/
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

theorem awayTest_integral (g : (L).H) :
    g ∈ awayTest T nd b z 1 ↔
      ∀ w : Pl, w ≠ z → g w ∈ (integralBox T nd b).U w := by
  rw [awayTest_iff]
  have id (w : Pl) (l : Idx) : coord 1 l w ∈ w.adicCompletionIntegers F :=
    ((integralBox T nd b).U w).one_mem l
  constructor
  · intro h w ne l
    have sub : coord g l w - coord 1 l w ∈ w.adicCompletionIntegers F := by
      simpa using h l w ne
    have mem := add_mem sub (id w l)
    rw [sub_add_cancel] at mem
    exact mem
  intro h l w ne
  have sub : coord g l w - coord 1 l w ∈ w.adicCompletionIntegers F :=
    sub_mem (h w ne l) (id w l)
  simpa using sub

theorem away_lattice_eq :
    letI := ((L).factor z).normal
    (lattice ((QuotientGroup.mk' (H)).comp (δ)) (awayLevel (U) (H)) : Set Γ) =
      outsideLevel b z 1 := by
  let _ := ((L).factor z).normal
  rw [outsideLevel_eq T nd]
  ext g
  exact ((integralBox T nd b).mem_away z ((δ) g)).trans (awayTest_integral T nd b z _).symm

theorem away_kernel_eq :
    letI := ((L).factor z).normal
    let f := (QuotientGroup.mk' (H)).comp (δ)
    let W := awayLevel (U) (H)
    ∀ x, x ∈ (p f W).ker ↔ ∀ n, x ∈ closure (j f W '' outsideLevel b z n) := by
  let _ := ((L).factor z).normal
  intro f W x
  simp only [outsideLevel_eq T nd]
  exact kernel_by_levels (δ) (H) (j f W) (p f W) (rational_dense _ _)
    (projection_continuous _ _) (fun _ => rfl) (awayTest T nd b z) (awayTest_clopen T nd b z)
    (awayTest_saturated T nd b z) (awayTest_separates T nd b z) x

end Fiber
end
end ACSP.Cayley.Double
