import ACSP.ParityBox

/-!
# Descent from the compact limiting product to actual open levels

At the exceptional primes other than r the limiting factor is the
identity. After multiplication by an integral scalar, its norm-one
elements are signs. At every other prime we use the actual local factor.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (β : Dˣ)
    {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A : Set (HeightOneSpectrum (𝓞 F))}

variable {R : ReductionAtTwo B r} (U : AtReduction J R)
    (reg : ∀ q : A, RegularAt J d β W q.val) (m : A → ℕ)
    {S : Set (HeightOneSpectrum (𝓞 F))}


variable (fin : A.Finite) (away : r ∉ A) (spare : v ∈ S)
    (good : ∀ w ∉ S, w ∉ A → w ≠ r → UnramifiedAt J d β W Z w)

set_option maxHeartbeats 1000000 in
include away spare good in
theorem parts (t : P.norms.ν.ker) (z : 𝔸ᶠ[F]ˣ) (hz : z ∈ (FiniteIdeles.integral F).units)
    (a : L.H) (ha : a ∈ (initial J d β U reg m fin).limitLevel S)
    (e : J.points.scalar z * a = t.val) :
    t ∈ (Subgroup.closure (Balls.factors (R.withSigns J) (supported P (insert v A))
      (places J d β reg) m W Z)).topologicalClosure := by
  apply P.norms.of_parts
  intro w
  apply Subgroup.subset_closure
  let y := P.norms.coordinate w t
  have he : y.val = J.scalar w (component w z) * a w :=
    congrArg (L.factor w).proj e.symm
  have h : a w ∈ (initial J d β U reg m fin).U w := ha.1 w
  by_cases hs : w ∈ S
  · rw [ha.2 w hs,mul_one] at he
    exact Or.inl (sign_part J R y _ he)
  by_cases hw : w = r
  · subst w
    rw [at_two J d β U reg m fin away] at h
    exact Or.inl (reduction_part J R y (U.full y
      (he.symm ▸ U.U.mul_mem (U.scalars (component_unit z hz r)) h)))
  by_cases hA : w ∈ A
  · let q : A := ⟨w,hA⟩
    have hm : a w ∈ localLevel J d (reg q).reg.2.some (m q) :=
      (prescribed J d β U reg m fin q) ▸ h
    exact Or.inr (Or.inr ⟨q,prescribed_part J d _ (reg q).reg.1 _ y _ _ hm he⟩)
  have ok := good w hs hA hw
  have hi : a w ∈ L.K w := (ordinary J d β U reg m w hA hw) ▸ h
  have mem : y.val ∈ L.K w := he.symm ▸ (L.K w).mul_mem (ok.scalars (component_unit z hz w)) hi
  refine Or.inr (Or.inl ⟨?_,ok.first y mem,ok.second y mem⟩)
  intro b hb
  have ne : w ∉ insert v A := by
    rintro (rfl|h')
    · exact hs spare
    exact hA h'
  exact (P.norms.part w).apart y b (Subtype.ext (hb w ne))

def limiting (T : Set Pl) (sub : T ⊆ S) (fs : S.Finite)
    (away : r ∉ A) (spare : v ∈ S)
    (good : ∀ w ∉ S, w ∉ A → w ≠ r → UnramifiedAt J d β W Z w) :
    Balls.LimitingLevel (P := fun w : Pl => w.adicCompletion F)
      (kernel J r) component T ((initial J d β U reg m fin).refinements S)
      (R.withSigns J) (supported P (insert v A)) (places J d β reg) m W Z where
  V₀ := (initial J d β U reg m fin).limitLevel S
  compact := (initial J d β U reg m fin).limit_compact S
  one a ha q hq := by rw [P.norms.at_place,ha.2 _ (sub hq),map_one]
  parts := by
    rintro t _ ⟨z,hz,rfl⟩ a ha e
    exact parts J d β U reg m fin away spare good t z hz a ha e
  shrink := (initial J d β U reg m fin).shrink S fs

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

