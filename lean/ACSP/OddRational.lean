import ACSP.StrongStabilizer
import ACSP.QuaternionicB
import ACSP.OneSurface

/-!
# Theorem B at odd ramification over the rationals

In the single-real-embedding case the given sign conditions yield
rational isotropy of the ambient, ternary and binary forms. This
supplies strong approximation for all three and perfectness for the
original rational group. A second application of the norm theorem gives
the rational isotropic vectors for the varying special unitary groups.
A single spectral comparison for the standard quasi-split group suffices.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} (r : RamifiedPrime B) [IsTotallyReal F] [Subsingleton (F →+* ℝ)]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (n : NormForms B.a) (hd : B.definite) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

set_option maxHeartbeats 2200000 in
theorem odd_rational
    {Δ : (r.model.coordinates (FiniteQuaternions.algebras B (n.ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s)).Definite}
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surfaces : Picard.OneSurface B.a)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (n.ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have norm := n.ambient hd
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have space := FiniteIsometries.opposite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have plane := FiniteIsometries.opposite (d := sig.diagonal m ∘ Sum.inl)
    (i := 0) (j := 1) norm neg pos
  have pair := FiniteIsometries.opposite (d := firstTwo (sig.diagonal m ∘ Sum.inl))
    (i := 0) (j := 1) norm neg pos
  have full := FiniteIsometries.arithmetic_of_isotropic space higher
  have three := FiniteIsometries.arithmetic_of_isotropic plane higherPlane
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group := full.perfect
  have perf : Group.IsPerfect H.group := Group.IsPerfect.ofSurjective
    (f := (sig.coordinates norm dim).toMonoidHom) (sig.coordinates norm dim).surjective
  have kernel_size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2 :=
    (order_in_coordinates ((T).diagonal u) (sig.coordinates norm dim).symm).trans size
  have split : ((S).actions s).SplitStrong :=
    ⟨(S).strong_stabilizer s pair,fun z _ _ x =>
      WittFrame.from_norms z n (sig.plane norm dim) (S) s x⟩
  exact odd_arithmetic_at_split r sig norm dim perf hd ((T).strong u space) ((S).strong s plane)
    split full.inverted three.inverted forms
    (surfaces.surfaces hd n (sig.plane norm dim) ((S).plane_standard s)) kernel_size U cp

end
end ACSP.Arithmetic


