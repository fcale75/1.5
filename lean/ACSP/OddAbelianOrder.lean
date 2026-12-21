import ACSP.AbelianDichotomy
import ACSP.RationalLocalB

/-! # The order of the abelianized congruence kernel at odd ramification

The plane argument proves invariance independently of the existence
of a nonzero metaplectic class. The local symplectic bound then suffices
for finiteness.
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

set_option maxHeartbeats 2400000 in
theorem odd_dichotomy (hd : B.definite) (r : RamifiedPrime B)
    {Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite}
    (rational : PerfectAndInverted ((T).diagonal u))
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group := rational.perfect
  have : SecondCountableTopology (N).H := FiniteIsometries.second B (sig.diagonal m) U cp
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
  obtain ⟨t,pt,_,_,⟨x⟩⟩ := further_place B 2 3
  let A := (S).productPlane T s u
  obtain ⟨J⟩ := PlaneCoordinates.odd_of_surfaces_at_split hd strong higherPlane surf forms
    (A.embedding.level U)
  have : Group.IsPerfect (r.ramified.group (sig.diagonal m ∘ Sum.inl)) :=
    (r.structure_at norm (sig.diagonal m ∘ Sum.inl)).1
  have : IsSimpleGroup (r.ramified.group (sig.diagonal m ∘ Sum.inl) ⧸
      Subgroup.center (r.ramified.group (sig.diagonal m ∘ Sum.inl))) :=
    (r.structure_at norm (sig.diagonal m ∘ Sum.inl)).2
  have posEntries : ∀ i, i ≠ Sum.inl 0 → sig.diagonal m i = 1 := positive_entries _ _
  have vanish := A.vanish (V := r.model) (Δ := Δ) cp plane.dense posEntries hd norm J
  have central := (T).at_split u x cp ambient.dense ((rational.inverted x.prime).level U)
  let place := A.place Q ((T).atPrime u x central) plane.dense
  have bound := FiniteIsometries.invariant_bound B (sig.diagonal m) U cp ambient.dense rational.inverted
  apply abelian_dichotomy ((T).diagonal u) U cp (sig.coordinates norm dim).symm ambient.dense bound
  intro ℓ hp
  obtain ⟨k,f,h,z⟩ := vanish ℓ hp
  exact ⟨k,f,h,invariant_in_coordinates ((T).diagonal u) U cp (sig.coordinates norm dim).symm
    (place.invariant cp ambient.dense posEntries hd norm z)⟩

set_option maxHeartbeats 2400000 in
theorem odd_abelian_order (hd : B.definite) (r : RamifiedPrime B)
    {Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite}
    (rational : PerfectAndInverted ((T).diagonal u))
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) ∣ 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nat.card (Ab (congruence ρ U cp).ker) = Nat.card (MeasurableMeta ρ) ∧
      Nat.card (Ab (congruence ρ U cp).ker) ∣ 2 ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := odd_dichotomy sig norm dim hd r rational higherPlane forms surf U cp
  exact ⟨(h.card_eq size).trans (order_in_coordinates ((T).diagonal u)
    (sig.coordinates norm dim).symm).symm,h.bound,h.finite⟩

end
end ACSP.Arithmetic
