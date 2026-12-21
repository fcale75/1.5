import ACSP.ThreeAuxiliaryPrimes
import ACSP.FiniteCharacterOrbits
import ACSP.SignaturePerfect
import ACSP.OddFiniteAbVanishing
import ACSP.AbelianSplitBound

/-! # Prime invariance from finite orbits after inversion -/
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
theorem odd_orbit_invariance (hd : B.definite) (r : RamifiedPrime B)
    {Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite}
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteOrbitsAway ((T).diagonal u) x.prime)
    (division : FiniteOrbitsAway ((S).diagonal s) r.v)
    (split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)))
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    PrimeInvariance ((T).diagonal u) U := by
  have := FiniteIsometries.signature_perfect B hd sig m
  have := FiniteIsometries.signature_plane_perfect B hd sig m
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
  have loc := FiniteIsometries.no_finite_images B (sig.diagonal m ∘ Sum.inl) norm
  have unb := split.mono (S' := AbelianAway ((S).diagonal s)) (fun _ h => h.abelian plane.dense loc)
  have vanish := PlaneCoordinates.vanish_unbounded hd norm
    (posEntries _ (by simp)) (posEntries _ (by simp)) strong surf forms level plane.dense
    (FiniteIsometries.dense_commutator B (sig.diagonal m ∘ Sum.inl) norm)
    (division.abelian plane.dense loc) unb
  have := FiniteIsometries.perfect_at B (sig.diagonal m) norm x.prime
  have central := ambientAb.abelian ambient.dense
    (FiniteIsometries.no_finite_images B (sig.diagonal m) norm)
  have c := central.centrality U cp ambient.dense
    (FiniteIsometries.dense_commutator B (sig.diagonal m) norm)
  let place := A.place Q ((T).atPrime u x c) plane.dense
  apply PrimeInvariance.of_fields ambient.dense
  intro ℓ hp
  have : Fact ℓ.Prime := ⟨hp⟩
  exact ⟨Coeff ℓ,inferInstance,inferInstance,place.invariant cp ambient.dense posEntries hd norm
    (A.embedding.vanish U plane.dense cp (vanish ℓ))⟩

end
end ACSP.Arithmetic

