import ACSP.QuaternionTopology
import ACSP.CompletionComparison
import ACSP.PlaneProjection

/-!
# Simultaneous quaternionic completions at any finite set of primes

The topology on the local quaternion algebra is the topology in the four
standard coordinates. At a split prime, the map to matrices is continuous
for this topology.
-/
namespace ACSP.Hermitian.QuaternionModel
open NumberField IsDedekindDomain Auxiliary Topology
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

abbrev completed (v : Pl) := B.Local (algebraMap F (v.adicCompletion F))

variable (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] [Nonempty S]

def finitePlaces : FinitePlaces B where
  S := S
  P s := s.val.adicCompletion F
  A s := B.completed s.val
  charA s := by
    constructor
    intro m n h
    have eq : (m : s.val.adicCompletion F) = (n : s.val.adicCompletion F) :=
      (algebraMap _ (B.completed s.val)).injective (by simpa only [map_natCast] using h)
    exact Nat.cast_injective eq
  v s := (FinitePlace.mk s.val).val
  nt s := PrimeTopology.nontrivial _
  sep _ _ h e := h (Subtype.ext (PrimeTopology.distinct _ e))
  norm s := PrimeTopology.norm s.val
  dense s := s.val.denseRange_algebraMap F
  localModel s := B.localModel _
  f := RingHom.pi (fun s : S => B.toLocal (algebraMap F (s.val.adicCompletion F)))
  st x := funext fun _ => B.local_star _ x
  coord x _ := B.local_vector _ x

private theorem vector_cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (a b : K) :
    Continuous (QuaternionAlgebra.linearEquivTuple a 0 b) :=
  (QuaternionAlgebra.linearEquivTuple a 0 b).toContinuousLinearEquiv.continuous

namespace Place
variable {B} {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])

abbrev prime := EmbeddingPrime.place x.σ

def field : x.prime.adicCompletion F ≃+* ℚ_[p] := (PrimeTopology.padic x.σ).choose

theorem field_ct : Continuous x.field := (PrimeTopology.padic x.σ).choose_spec.1

theorem field_symm_ct : Continuous x.field.symm := (PrimeTopology.padic x.σ).choose_spec.2.1

theorem field_apply (a : F) :
    x.field (algebraMap F (x.prime.adicCompletion F) a) = x.σ a :=
  (PrimeTopology.padic x.σ).choose_spec.2.2 a

def matrixAt : B.completed x.prime → Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  fun z => x.δ ((B.localModel x.σ).vector (fun i =>
    x.field ((B.localModel (algebraMap F (x.prime.adicCompletion F))).vector.symm z i)))

theorem matrixAt_continuous : Continuous x.matrixAt := by
  have h : Continuous (B.localModel (algebraMap F (x.prime.adicCompletion F))).vector.symm :=
    vector_cont _ _
  have k := ((B.localModel x.σ).vector.trans x.δ.toLinearEquiv).toContinuousLinearEquiv.continuous
  exact k.comp (continuous_pi fun i => x.field_ct.comp ((continuous_apply i).comp h))

theorem matrixAt_rational (z : D) :
    x.matrixAt (B.toLocal (algebraMap F (x.prime.adicCompletion F)) z) = x.δ (B.toLocal x.σ z) := by
  obtain ⟨y,rfl⟩ := B.vector.surjective z
  simp only [matrixAt,B.local_vector,LinearEquiv.symm_apply_apply,x.field_apply]

end Place
end
end ACSP.Hermitian.QuaternionModel
