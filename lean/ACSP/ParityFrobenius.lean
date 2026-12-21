import ACSP.ParityRationalPrime

/-!
# The local Galois data and the choice of degree-one primes

The local data are independent of the quaternion algebra and of all
spaces of functions. DegreeOneChebotarev supplies the density statement
from the upper bounds for all primes used in the Hecke argument. The residue homomorphism at a place extends
reduction in the sense that rational local units remain units.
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
variable (C : FiniteIdeles.Reciprocity F)


def degreeOne (v : Pl) : Prop :=
  v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1 ∧
    Balls.DegreeOneAt v (below v) ∧ below v ≠ 2

theorem prime_norm (h : degreeOne v) : v.asIdeal.absNorm.Prime := by
  rw [norm_prime,h.2.1,pow_one]
  exact below_prime v

structure Residues (v : Pl) where
  O : Subring (AlgebraicClosure F)
  val : ∀ x : AlgebraicClosure F, x ∈ O ∨ x⁻¹ ∈ O
  R : Type
  [field : Field R]
  red : O →+* R
  units : ∀ a : Fˣ, component v ((data F).δ a) ∈ localUnits v →
    ∃ u : O, u.val = algebraMap F (AlgebraicClosure F) a.val ∧ red u ≠ 0
  inertia : ∀ g ∈ C.inertia v, ∀ x y : O, g x.val = y.val → red x = red y

structure InertiaInput : Prop where
  unramified : UnramifiedValues C.inertia ∅
  inside : ∀ w, C.inertia w ≤ (C.decomposition w).range
  generate : ∀ w, (C.decomposition w).range ≤ (Subgroup.closure
    (insert (C.frob w) (C.inertia w : Set (Galois F)))).topologicalClosure
  residue : ∀ w, Nonempty (Residues C w)

structure GaloisInput : Prop extends InertiaInput C where
  dense : DegreeOneDense C.frob {w | degreeOne w} below

def twoUnit (F : Type) [Field F] [NumberField F] : Fˣ := Units.mk0 2 two_ne_zero

theorem action_almost (H : GaloisInput C) (a : Fˣ) :
    ∀ᶠ w : Pl in cofinite,
      Nonempty (OddFrobenius (C.decomposition w) (C.inertia w) (C.frob w) a) := by
  filter_upwards [(coordinates F ((data F).δ (twoUnit F))).eventually,
    (coordinates F ((data F).δ a)).eventually] with w ht ha
  obtain ⟨D⟩ := H.residue w
  let _ := D.field
  refine ⟨⟨C.frob_in_range w,H.generate w,D.O,D.val,D.R,?_,D.red,D.units a ha,D.inertia⟩⟩
  obtain ⟨x,hx,nz⟩ := D.units (twoUnit F) ht
  change x.val = algebraMap F (AlgebraicClosure F) 2 at hx
  rw [map_ofNat] at hx
  have eq : x = 2 := Subtype.ext hx
  rwa [eq,map_ofNat] at nz

theorem GaloisInput.dense_outside {C : FiniteIdeles.Reciprocity F} (H : GaloisInput C)
    {S : Set (HeightOneSpectrum (𝓞 F))} (fin : S.Finite) :
    DegreeOneDense C.frob {w | degreeOne w ∧ w ∉ S} below := by
  intro T ft
  apply (H.dense (T ∪ below '' S) (ft.union (fin.image _))).mono
  rintro x ⟨q,hq,out,e⟩
  exact ⟨q,⟨hq,fun h => out (Or.inr ⟨q,h,rfl⟩)⟩,fun h => out (Or.inl h),e⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic


