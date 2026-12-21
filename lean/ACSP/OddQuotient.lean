import ACSP.QuotientVanishing
import ACSP.OddBetti

/-!
# The geometric input for the standard unitary similitude group

The symmetric space and its rational action are fixed throughout.
Only the level away from the auxiliary prime and the point in the
spectrum of the centre vary.
-/
namespace ACSP.Picard.Sim.Away
open NumberField Matrix Shear Topology Arithmetic
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] [Field k] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {t : ℕ}
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space

namespace Ambient
variable {H : Mat (QuadraticAlgebra F a 0)} (D : Ambient t H)

def quotients [Fact t.Prime] [Finite I] (k : Type) [Field k] (σ : I → E →+* ℚ_[t])
    (Y : Domain (GU H)) : Prop :=
  ∃ V : OpenSubgroup D.T, ∀ U : OpenSubgroup D.T, U ≤ D.base ⊓ V →
    Cosets.QuotientVanishing D.diag (atSplit σ (fun _ => 1)) U.toSubgroup k Y

theorem betti_of_quotients [Fact t.Prime] [Finite I] {σ : I → E →+* ℚ_[t]}
    {Y : Domain (GU H)} (h : D.quotients k σ Y) : D.betti k σ := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L,fun U hu => (hL U hu).betti⟩

end Ambient
end
end ACSP.Picard.Sim.Away

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian Hermitian.QuaternionModel Arithmetic QuasiSplit
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]

section
variable (a : F) [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

def OneQuotient (Y : Sim.Domain (Sim.GU (witt (1 : E)))) : Prop :=
  IsCMField E → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
      (Sim.Away.full t (witt (1 : E))).quotients (AlgebraicClosure (ZMod ℓ)) τ Y

theorem OneQuotient.betti {Y : Sim.Domain (Sim.GU (witt (1 : E)))}
    (h : OneQuotient a Y) : OneBetti a := by
  intro cm ℓ hl
  obtain ⟨b,v⟩ := h cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  exact Sim.Away.Ambient.betti_of_quotients _ (v t gt large ne st τ ex)

end
end
end ACSP.Picard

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
theorem odd_quotient
    {Y : Picard.Sim.Domain (Picard.Sim.GU (QuasiSplit.witt (1 : QuadraticAlgebra F B.a 0)))}
    {Δ : (r.model.coordinates (FiniteQuaternions.algebras B (n.ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s)).Definite}
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.ClassicalForms Δ) (surfaces : Picard.OneQuotient B.a Y)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (n.ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_betti r sig n hd dim higher higherPlane forms (surfaces.betti _) size U cp

end
end ACSP.Arithmetic
