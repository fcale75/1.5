import ACSP.CentralSplitPlane
import ACSP.CentralOddOrder
import ACSP.QuaternionicCuspidal

/-!
# The split branch of Theorem B

A non-invariant character forces the local invariant at every place
above 2 to agree with Hamilton's algebra. This deduction uses centrality
after inversion for the ambient group, the plane and the stabilizer.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local notation "Q" => IsometryFactors.actions (FiniteIsometries.factors B
  (sig.diagonal m ∘ Sum.inl)) (FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl))

local notation "Z" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

set_option maxHeartbeats 4200000 in
include dim in
theorem split_place_vanishing (hd : B.definite) (away : B.splitAway)
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (central : CentralAway ((T).diagonal u) x.prime)
    (centralPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (smaller : ∀ v, CentralInSubgroup ((S).diagonal s)
      (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v)
    (forms : FiniteIsometries.SplitDefinite (sig.diagonal m ∘ Sum.inl) Z)
    (surf : (Q).Surfaces)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((T).diagonal u) U k := by
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have plane := FiniteIsometries.strong_indefinite (d := sig.diagonal m ∘ Sum.inl)
    (i := 0) (j := 1) norm neg pos
  have pair := FiniteIsometries.strong_indefinite (d := firstTwo (sig.diagonal m ∘ Sum.inl))
    (i := 0) (j := 1) norm neg pos
  have unitary := FiniteIsometries.frame_approximation hd (sig.plane norm dim)
  have strong : (Q).SplitStrong := ⟨(S).strong_stabilizer_of_dense s pair.dense,unitary⟩
  let A := (S).productPlane T s u
  have posEntries : ∀ i, i ≠ Sum.inl 0 → sig.diagonal m i = 1 := positive_entries _ _
  have level := A.embedding.level_compact U cp
  have ar := forms.central_arithmetic hd norm strong surf centralPlane smaller level
    plane.dense pair.dense
  have props := properties ((S).diagonal s) _ level plane.dense
  have input := ar.input level plane.dense (posEntries _ (by simp)) (posEntries _ (by simp))
    hd norm props.1
  have := compact_kernel (FiniteIsometries.diagonal B (sig.diagonal m ∘ Sum.inl)) _ level
  have := FiniteIsometries.perfect_at B (sig.diagonal m) norm x.prime
  have c := central.centrality _ U _ cp ambient.dense
    (FiniteIsometries.dense_commutator B (sig.diagonal m) norm)
  let place := A.place Q ((T).atPrime u x c) plane.dense
  intro ℓ hp
  have : Fact ℓ.Prime := ⟨hp⟩
  refine ⟨Coeff ℓ,inferInstance,inferInstance,?_⟩
  apply place.invariant cp ambient.dense posEntries hd norm
  apply A.embedding.vanish U plane.dense cp
  intro z
  by_contra nz
  exact nonHamilton ((LocalQuaternion.invariants_everywhere B).identify hd away
    (input.parity props.2.1 nz).2)

set_option maxHeartbeats 4200000 in
include dim in
theorem split_central_vanishing (hd : B.definite) (away : B.splitAway)
    (nonHamilton : ¬ Hamilton F D)
    (central : ∀ v, CentralAway ((T).diagonal u) v)
    (centralPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (smaller : ∀ v, CentralInSubgroup ((S).diagonal s)
      (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v)
    (forms : FiniteIsometries.SplitDefinite (sig.diagonal m ∘ Sum.inl) Z)
    (surf : (Q).Surfaces)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((T).diagonal u) U k := by
  obtain ⟨t,_,_,_,⟨x⟩⟩ := further_place B 2 3
  exact split_place_vanishing sig norm dim hd away nonHamilton x (central x.prime) centralPlane
    smaller forms surf U cp

end
end ACSP.Arithmetic
