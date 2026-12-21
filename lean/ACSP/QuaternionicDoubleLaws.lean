import ACSP.QuaternionicResidualConductor
import ACSP.MilnorLocalLaws
import ACSP.AbelianDegreeOne

/-! # A double class on the quaternionic group via algebraic multiplication laws -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries


def realCoordinate (B : QuaternionModel F D) {I : Type} [Fintype I] [DecidableEq I]
    (d : I → Fˣ) (τ : F →+* ℝ) :
    (B.hermitian d).group →* RealIsometries.points B d τ :=
  (LocalIsometry.model (B.localModel τ) (localDiagonal d τ)).symm.toMonoidHom.comp (B.localGroup d τ)

def QuaternionicLaws (B : QuaternionModel F D) {I : Type} [Fintype I] [DecidableEq I]
    (d : I → Fˣ) : Prop :=
  ∃ A : Milnor.LocalLaws (FiniteIsometries.diagonal B d),
    ∀ τ : F →+* ℝ, Nonempty (Milnor.RealLaw A.rational τ (realCoordinate B d τ))

omit [IsTotallyReal F] [CharZero D] [FiniteDimensional D W] in
include hd in
theorem quaternionic_double_laws
    (laws : QuaternionicLaws B (sig.diagonal m)) : HasDoubleClass ((T).diagonal u) := by
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  obtain ⟨A,real⟩ := laws
  exact A.double (second_at B (sig.diagonal m)) (G := RealIsometries.points B (sig.diagonal m))
    (realCoordinate B (sig.diagonal m)) real

set_option maxHeartbeats 1500000 in
omit [CharZero D] in
theorem quaternionic_order_laws
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (inv : PrimeInvariance ((T).diagonal u) U)
    (higher : ∀ᶠ v in cofinite, AtOdd.degreeOne v → TrivialAbAway ((T).diagonal u) v)
    (laws : QuaternionicLaws B (sig.diagonal m)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := degree_one_dichotomy B (sig.diagonal m) U cp inv higher
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm
  exact ⟨h.iso.mpr (quaternionic_double_laws sig hd laws),h.finite⟩

end
end ACSP.Arithmetic
