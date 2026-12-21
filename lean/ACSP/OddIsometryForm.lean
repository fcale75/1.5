import ACSP.RamifiedNormal
import ACSP.MeasurableTransgression
import ACSP.AdelicCountable
import ACSP.BinaryStandard
import ACSP.FiniteIsometries
import ACSP.RamifiedPrime
import ACSP.NormalForms
import ACSP.TransgressionCoordinates
import ACSP.OddIsometries
import ACSP.OddForm

/-! # The congruence kernel of the original Hermitian lattice at odd ramification -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime]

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

/-- The map on rational points in an orthogonal basis extending the given vector. -/
def isometryDiagonal :
    H.group →* (N).H :=
  ((T).diagonal u).comp (sig.coordinates norm dim).symm.toMonoidHom

set_option maxHeartbeats 1800000 in
theorem odd_isometry_form
    {U : OpenSubgroup (N).H}
    {Δ : (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s)).Definite}
    (perf : Group.IsPerfect H.group)
    (cp : IsCompact (U : Set (N).H)) (hd : B.definite)
    (dense : DenseRange ((T).diagonal u)) (plane : DenseRange ((S).diagonal s))
    (x : Place B ℚ_[t]) (csp : (T).invertedAt u U x.prime)
    (J : PlaneCoordinates.Hypotheses Δ (((S).productPlane T s u).embedding.level U))
    (size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : Group.IsPerfect H.group := perf
  have : SecondCountableTopology (N).H :=
    FiniteIsometries.second B (sig.diagonal m) U cp
  let δ := measurable_transgression (isometryDiagonal sig norm dim) U cp
    (change_dense ((T).diagonal u) (sig.coordinates norm dim).symm dense) size
  have : Group.IsPerfect (r.ramified.group (sig.diagonal m ∘ Sum.inl)) :=
    (r.structure_at norm (sig.diagonal m ∘ Sum.inl)).1
  have : IsSimpleGroup (r.ramified.group (sig.diagonal m ∘ Sum.inl) ⧸
      Subgroup.center (r.ramified.group (sig.diagonal m ∘ Sum.inl))) :=
    (r.structure_at norm (sig.diagonal m ∘ Sum.inl)).2
  let α := (sig.coordinates norm dim).symm
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group :=
    Group.IsPerfect.ofSurjective (f := α.toMonoidHom) α.surjective
  have sign := change_sign (isometryDiagonal sig norm dim) U cp
    (sig.coordinates norm dim) δ size
  have back : (isometryDiagonal sig norm dim).comp (sig.coordinates norm dim).toMonoidHom =
      (T).diagonal u := by
    ext g
    simp [isometryDiagonal]
  rw [back] at sign
  obtain ⟨κ,ck,surj,met⟩ := sign
  have eq := (S).odd_isometries T s u (V := r.model) (Δ := Δ) cp dense plane (positive_entries _ _)
    hd norm x csp J κ ck surj met
  let iso := (abEquiv (change_kernel ((T).diagonal u) U cp α).some).trans eq.choose
  exact ⟨⟨iso⟩,Finite.of_injective iso iso.injective⟩

end
end ACSP.Arithmetic
