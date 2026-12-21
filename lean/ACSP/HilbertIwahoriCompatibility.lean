import ACSP.HilbertIwahori
import ACSP.CrystallineDualLattice
import ACSP.OddPlaceInputs

/-! # Local–global compatibility at an Iwahori level over two

Use the filtered module of a semistable representation. All we ask
of local–global compatibility on the Weil–Deligne side is the equality
of monodromy operators in one embedding, up to change of basis.
The theorem on morphisms is independent of Hilbert modular forms. -/
namespace ACSP.TwoLines
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2

/-- Relation between a semistable representation with filtration jumps
in [0,1] and its filtered module in bases over the coefficient field. -/
abbrev SemistableModule (K : Type) [Field K] :=
  (Galois K →* GL (Fin 2) (PadicAlgCl 2)) →
    ∀ {I J : Type} [Finite I], Filtered (PadicAlgCl 2) I J → Prop

variable {K : Type} [Field K]

def SemistableModule.fullyFaithful (D : SemistableModule K) : Prop :=
  ∀ (r : Galois K →* GL (Fin 2) L) {I J : Type} [Finite I]
    (M : Filtered L I J), D r M → Nonempty (TateComparison r M)

/-- The chosen component of monodromy is identified after scalar extension.
An unramified twist does not change this part of the parameter. -/
def SemistableModule.matchN (D : SemistableModule K) (ι : L ≃+* ℂ)
    (r : Galois K →* GL (Fin 2) L) (N : Two ℂ) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (M : Filtered L I J), D r M ∧
    ∃ (i : I) (u : GL (Fin 2) ℂ), N = u.val * ι.toRingHom.mapMatrix (M.N i) * (u⁻¹).val

theorem SemistableModule.matchN.nonzero {D : SemistableModule K}
    {ι : L ≃+* ℂ} {r : Galois K →* GL (Fin 2) L} {N : Two ℂ}
    (h : D.matchN ι r N) (ff : D.fullyFaithful) (nz : N ≠ 0) : NonzeroMonodromy r := by
  obtain ⟨I,J,fin,M,st,i,u,eq⟩ := h
  refine ⟨I,J,fin,M,?_,ff r M st⟩
  intro z
  exact nz (by rw [eq,z,Pi.zero_apply,map_zero,mul_zero,zero_mul])

end
end ACSP.TwoLines

namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open QuadraticForms
open TwoLines TwoLines.LatticeAtTwo
variable {v : HeightOneSpectrum (𝓞 F)}

def SteinbergParameter (ll : Correspondence F) : Prop :=
  ∀ (w : Pl) (π : GLFactor w), π.special → (ll w π).monodromy ≠ 0

def IwahoriCompatibility (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (ι : K₂ ≃+* ℂ) (v : Pl) (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (D : SemistableModule (v.adicCompletion F)) : Prop :=
  ∀ π ∈ forms, (π v).iwahori → ∃ ρ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ w : Pl, AwayFromTwo w → (ll w (π w)).compatible ι ρ) ∧
    let r := ρ.comp ((quadraticReciprocity F).decomposition v)
    ((π v).spherical → crystalline01 C r) ∧
    D.matchN ι r (ll v (π v)).monodromy

end
end ACSP.LocalGroups
