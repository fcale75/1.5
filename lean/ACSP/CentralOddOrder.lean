import ACSP.FiniteIsometryPerfect
import ACSP.CentralOddPlane
import ACSP.OddAbelianOrder

/-!
# Odd ramification using centrality after inversion

The restriction argument uses perfectness at the finite places. Only
the order calculation uses perfectness of the ambient rational group.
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

set_option maxHeartbeats 3500000 in
include dim in
theorem odd_place_vanishing (hd : B.definite) (r : RamifiedPrime B)
    {Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite}
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (central : CentralAway ((T).diagonal u) x.prime)
    (centralPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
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
  have : Group.IsPerfect (r.ramified.group (sig.diagonal m ∘ Sum.inl)) :=
    (r.structure_at norm (sig.diagonal m ∘ Sum.inl)).1
  have : IsSimpleGroup (r.ramified.group (sig.diagonal m ∘ Sum.inl) ⧸
      Subgroup.center (r.ramified.group (sig.diagonal m ∘ Sum.inl))) :=
    (r.structure_at norm (sig.diagonal m ∘ Sum.inl)).2
  have posEntries : ∀ i, i ≠ Sum.inl 0 → sig.diagonal m i = 1 := positive_entries _ _
  have level := A.embedding.level_compact U cp
  have J := PlaneCoordinates.adelic_of_centrality hd strong surf forms level plane.dense
    (FiniteIsometries.dense_commutator B (sig.diagonal m ∘ Sum.inl) norm) centralPlane
  have vanish := J.vanish level plane.dense (posEntries _ (by simp)) (posEntries _ (by simp))
    hd norm
  have := FiniteIsometries.perfect_at B (sig.diagonal m) norm x.prime
  have c := central.centrality _ U _ cp ambient.dense
    (FiniteIsometries.dense_commutator B (sig.diagonal m) norm)
  let place := A.place Q ((T).atPrime u x c) plane.dense
  intro ℓ hp
  obtain ⟨k,f,h,z⟩ := vanish ℓ hp
  exact ⟨k,f,h,place.invariant cp ambient.dense posEntries hd norm
    (A.embedding.vanish U plane.dense cp z)⟩

set_option maxHeartbeats 3500000 in
include dim in
theorem odd_central_vanishing (hd : B.definite) (r : RamifiedPrime B)
    {Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite}
    (central : ∀ v, CentralAway ((T).diagonal u) v)
    (centralPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((T).diagonal u) U k := by
  obtain ⟨t,_,_,_,⟨x⟩⟩ := further_place B 2 3
  exact odd_place_vanishing sig norm dim hd r x (central x.prime) centralPlane
    forms surf U cp

set_option maxHeartbeats 2600000 in
theorem odd_central_order (hd : B.definite) (r : RamifiedPrime B)
    {Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite}
    (perf : Group.IsPerfect (B.hermitian (sig.diagonal m)).group)
    (central : ∀ v, CentralAway ((T).diagonal u) v)
    (centralPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have := perf
  have : SecondCountableTopology (N).H := FiniteIsometries.second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  obtain ⟨_,_,_,_,_,_,iso⟩ := invariant_characters ((T).diagonal u) U cp ambient.dense size
  obtain ⟨j,_⟩ := iso (odd_central_vanishing sig norm dim hd r central
    centralPlane forms surf U cp)
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic
