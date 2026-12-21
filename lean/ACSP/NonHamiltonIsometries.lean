import ACSP.MeasurableTransgression
import ACSP.AdelicCountable
import ACSP.IsometryTests

/-! # Recognition and Theorem B for the original Hermitian space -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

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

set_option maxHeartbeats 1800000 in
theorem recognize_isometry_form
    {U : OpenSubgroup (N).H}
    (cp : IsCompact (U : Set (N).H)) (hd : B.definite)
    (dense : DenseRange ((T).diagonal u)) (plane : DenseRange ((S).diagonal s))
    (csp : ∀ v, (T).invertedAt u U v)
    (input : FiniteIsometries.Tests norm (((S).productPlane T s u).embedding.level U))
    {ℓ : ℕ} [Fact ℓ.Prime]
    {x : X (GroupOf (isometryDiagonal sig norm dim) U)
      (p (isometryDiagonal sig norm dim) U).ker (Coeff ℓ)} (nx : x ≠ 0) :
    ℓ = 2 ∧ Hamilton F D := by
  by_contra ne
  obtain ⟨t,pt,_,_,⟨w⟩⟩ := further_place B ℓ 3
  let E := (S).productPlane T s u
  have loc := E.place ((S).actions s) ((T).atPrime u w ((T).at_split u w cp dense (csp w.prime))) plane
  apply nx
  apply invariant_in_coordinates ((T).diagonal u) U cp (sig.coordinates norm dim).symm
  apply loc.invariant cp dense (positive_entries _ _) hd norm
  apply E.embedding.vanish U plane cp
  intro z
  by_contra nz
  exact ne ((input.plane norm hd (E.embedding.level_compact U cp) plane).recognize (E.embedding.level_compact U cp) plane
    (positive_entries _ _ _ (by simp)) (positive_entries _ _ _ (by simp)) hd norm nz)

set_option maxHeartbeats 1400000 in
theorem nonHamilton_isometry_form
    {U : OpenSubgroup (N).H}
    (perf : Group.IsPerfect H.group)
    (cp : IsCompact (U : Set (N).H)) (hd : B.definite)
    (dense : DenseRange ((T).diagonal u)) (plane : DenseRange ((S).diagonal s))
    (csp : ∀ v, (T).invertedAt u U v)
    (input : FiniteIsometries.Tests norm (((S).productPlane T s u).embedding.level U))
    (nonHamilton : ¬ Hamilton F D)
    (size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : Group.IsPerfect H.group := perf
  have : SecondCountableTopology (N).H :=
    FiniteIsometries.second B (sig.diagonal m) U cp
  let δ := measurable_transgression (isometryDiagonal sig norm dim) U cp
    (change_dense ((T).diagonal u) (sig.coordinates norm dim).symm dense) size
  apply abelianization_of_invariants (isometryDiagonal sig norm dim) U cp δ size
  intro ℓ hl x
  by_contra nx
  exact nonHamilton (recognize_isometry_form sig norm dim cp hd dense plane csp input nx).2

end
end ACSP.Arithmetic


