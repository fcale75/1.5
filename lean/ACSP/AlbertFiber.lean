import ACSP.AlbertBasis
import ACSP.AlbertNormTopology
import ACSP.AlbertMatrixLevel
import ACSP.IntegralCoefficients

/-! # The automorphism group in the completion of a rational octonion algebra -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert


structure Fiber (M : Composition F V) (v : HeightOneSpectrum (𝓞 F)) where
  O : Type
  [ring : NormedEntries O]
  [normed : NormedSpace (v.adicCompletion F) O]
  [conj : StarRing O]
  [scalar : IsScalarTower (v.adicCompletion F) O O]
  [comm : SMulCommClass (v.adicCompletion F) O O]
  [nt : Nontrivial O]
  [finite : FiniteDimensional (v.adicCompletion F) O]
  N : Composition (v.adicCompletion F) O
  e : Composition.Extension M N (algebraMap F (v.adicCompletion F))
  dim : finrank F V = finrank (v.adicCompletion F) O

attribute [instance] Fiber.ring Fiber.normed Fiber.conj Fiber.scalar Fiber.comm Fiber.nt Fiber.finite

namespace Fiber
variable (T : Fiber M v)

def weight (d : Fˣ) (v : Pl) : (v.adicCompletion F)ˣ :=
  Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom d

theorem weight_val (d : Fˣ) (v : Pl) :
    algebraMap F (v.adicCompletion F) d.val = (weight d v).val := rfl

omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V] in
theorem starLaw : ScalarStar Kᵥ T.O := T.N.scalar

abbrev points (d : Fˣ) := automorphisms (weights (weight d v)) T.starLaw

variable {I : Type} [Fintype I] [DecidableEq I] (nd : M.Nondegenerate)
    (b : Basis I F (space (weights d) S))

def basis := T.e.basis S T.starLaw (weight_val d v) T.dim nd b

def loc (d : Fˣ) (S : ScalarStar F V) : automorphisms (weights d) S →* T.points d :=
  T.e.automorphism S T.starLaw (weight_val d v) T.dim nd

theorem loc_entry (g : Γ) (i j : I) :
    LocalAlbert.mat (T.basis nd b) (T.loc nd d S g) i j =
      algebraMap F Kᵥ (b.coord i (g.val (b j))) := by
  rw [LocalAlbert.entry (T.basis nd b) (T.loc nd d S g),basis,T.e.basis_apply]
  unfold loc
  rw [T.e.automorphism_apply,T.e.basis_coord]

def level : OpenSubgroup (T.points d) :=
  LocalAlbert.level (T.basis nd b) (v.adicCompletionIntegers F).toSubring (Valued.isOpen_integer _)

theorem level_compact : CompactSpace (T.level nd b) :=
  LocalAlbert.level_compact (T.basis nd b) (v.adicCompletionIntegers F).toSubring _
    (isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v))

end Fiber
end
end ACSP.Cayley.Double
