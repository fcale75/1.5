import ACSP.ArithmeticPrimes
import ACSP.RationalArtin
import ACSP.RationalQuaternionNorm
import ACSP.ArithmeticAttachments
import ACSP.MatrixMotion
import ACSP.OneVanishing

/-!
# Theorem B over the rationals with a fixed complex ball quotient

The domain is now the space of negative lines of the standard
ternary Hermitian form. The spectral input concerns the direct
limit of the singular cohomology of the actual orbit spaces.
The finite order reciprocity law follows from the cyclotomic character.
-/
namespace ACSP.Picard
open NumberField NegativeLines
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)]

def BallVanishing : Prop :=
  ∀ ha : ∀ σ : F →+* ℝ, σ a < 0, ∃ φ : QuadraticAlgebra F a 0 →+* ℂ,
    OneVanishing a (symmetricSpace φ (conjugate_quadratic ha φ))

theorem BallVanishing.quotient [Subsingleton (F →+* ℝ)] (s : BallVanishing a)
    (ha : ∀ σ : F →+* ℝ, σ a < 0) :
    ∃ Y, OneQuotient a Y := by
  obtain ⟨φ,h⟩ := s ha
  exact ⟨_,h.quotient a (bounded φ (conjugate_quadratic ha φ) (equal_norms ha φ))⟩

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
    (sig : Signature H σ e a) (hd : B.definite) (dim : 3 + m = finrank D W)

local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))
local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

set_option maxHeartbeats 2200000 in
theorem odd_surface
    (ch : (Counting.byNorm F).Chebotarev FiniteIdeles.frobeniusAt)
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments r.model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) (FiniteIdeles.primes ch)
      (FiniteIdeles.RationalPlace.reciprocity (FiniteIdeles.primes ch) (FiniteIdeles.primes_arithmetic ch)))
    (surfaces : Picard.BallVanishing B.a)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  obtain ⟨Y,h⟩ := surfaces.quotient B.a (fun ν => (hd ν).1)
  exact odd_quotient r sig norm₀ hd dim higher higherPlane
    ((forms.parameters (FiniteIdeles.primes_arithmetic ch) hd ((norm₀).ambient hd)).forms
      hd ((norm₀).ambient hd)) h size U cp

end
end ACSP.Arithmetic
