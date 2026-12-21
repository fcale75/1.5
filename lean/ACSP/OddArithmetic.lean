import ACSP.SurfaceTheorem
import ACSP.PlaneSurfaces
import ACSP.OddIsometryForm

/-!
# The odd ramification case from level-independent inputs

The conclusion holds at every compact open level. The two higher rank
congruence theorems can each be supplied at a single level for each
inverted place. Neither the choice of the auxiliary split prime nor any
inclusion of a split subgroup in an adelic closure is an input.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} (r : RamifiedPrime B) [IsTotallyReal F]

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

set_option maxHeartbeats 1800000 in
theorem odd_arithmetic_at_split
    {Δ : (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s)).Definite}
    (perf : Group.IsPerfect H.group)
    (hd : B.definite)
    (ambient : StrongApproximation ((T).diagonal u) ⊤ (fun _ => ⊤))
    (plane : StrongApproximation ((S).diagonal s) ⊤ (fun _ => ⊤))
    (strong : (Q).SplitStrong)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : (Q).Surfaces)
    (size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  obtain ⟨t,pt,_,_,⟨x⟩⟩ := further_place B 2 3
  obtain ⟨J⟩ := PlaneCoordinates.odd_of_surfaces_at_split hd strong higherPlane
    surf forms
    (((S).productPlane T s u).embedding.level U)
  exact odd_isometry_form r sig norm dim perf cp hd ambient.dense plane.dense x
    ((higher x.prime).level U) J size

set_option maxHeartbeats 1800000 in
theorem odd_arithmetic
    {Δ : (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s)).Definite}
    (perf : Group.IsPerfect H.group)
    (hd : B.definite)
    (ambient : StrongApproximation ((T).diagonal u) ⊤ (fun _ => ⊤))
    (plane : StrongApproximation ((S).diagonal s) ⊤ (fun _ => ⊤))
    (strong : (Q).Strong)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surf : SurfaceTheorem B (sig.diagonal m ∘ Sum.inl))
    (size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_arithmetic_at_split r sig norm dim perf hd ambient plane strong.at_split higher
    higherPlane forms (AmbientPlane.LocalActions.surfaces ((S).plane_standard s) surf) size U cp

end
end ACSP.Arithmetic


