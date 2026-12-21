import ACSP.AlbertParameters
import ACSP.AlbertUniformizer
import ACSP.AlbertSquarePrime
import ACSP.AlbertFiber

/-! # Choosing the local division quaternion algebra inside the octonions -/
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

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I

open scoped Quaternion


theorem auxiliary (d : Fˣ) (dim : finrank F V = 8) (ani : ∀ x : V, x ≠ 0 → M.norm x ≠ 0) :
    ∃ w z : Pl, w ≠ z ∧ (2 : 𝓞 F) ∉ w.asIdeal ∧
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      ∃ P : (T w).N.Pair, NoZeroDivisors ℍ[w.adicCompletion F,P.a,P.b] ∧
        Nonempty (Coordinates (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] (T w).O) := by
  obtain ⟨A⟩ := Composition.axes dim ani
  obtain ⟨w,z,ne,odd,split,root⟩ := square_primes d A.coefficients
  obtain ⟨a,b,ha,hb,ns⟩ := at_odd_place w odd
  obtain ⟨P,rfl,rfl⟩ := A.realize (T w).e split a b
  have div : NoZeroDivisors ℍ[w.adicCompletion F,P.a,P.b] :=
    (BinarySplit.norm_or_division P.model ha).resolve_left ns
  have reg := (T w).e.nondegenerate (T w).dim (Composition.trace_regular ani)
  obtain ⟨W,_⟩ := P.doubling ((T w).dim.symm.trans dim) reg ha hb
  exact ⟨w,z,ne,odd,root,P,div,⟨W⟩⟩

end Fiber
end
end ACSP.Cayley.Double
