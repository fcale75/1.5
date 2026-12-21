import ACSP.RecurrentPowers
import ACSP.PellIsometry
import ACSP.FiniteIsometries

/-!
# The trace bounds powers at every finite place

The powers of a norm-one element u of integral trace lie in the
module spanned by 1 and u over the integers of the base field.
-/
namespace ACSP.Arithmetic.Pell
open NumberField NumberField.Units
noncomputable section
open Hermitian Hermitian.QuaternionModel Module Topology IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] {r : F} {u : QuadraticAlgebra F r 0}
    (eq : u.re ^ 2 - r * u.im ^ 2 = 1) (int : IsIntegral ℤ (u.re + u.re))
    (v : HeightOneSpectrum (𝓞 F))
local notation "E" => QuadraticAlgebra F r 0
local notation "K" => v.adicCompletion F
local notation "σ" => algebraMap F (v.adicCompletion F)

omit [NumberField F] in
include eq int in
theorem coefficients (n : ℕ) :
    ∃ a b : 𝓞 F, (u^n).re = (a : F)*u.re + b ∧ (u^n).im = (a : F)*u.im := by
  induction n with
  | zero =>
    refine ⟨0,1,?_⟩
    rw [pow_zero,show (1:E).re = 1 from rfl,show (1:E).im = 0 from rfl]
    simp
  | succ n ih =>
    obtain ⟨a,b,x,y⟩ := ih
    let t : 𝓞 F := ⟨_,int⟩
    refine ⟨a*t+b,-a,?_⟩
    rw [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,x,y]
    rw [show ((a*t+b : 𝓞 F) : F) = (a:F) * (u.re + u.re) + b from rfl,
      show ((-a : 𝓞 F) : F) = -(a:F) from rfl]
    constructor
    · linear_combination -(a:F) * eq
    ring

theorem bounded_integer (a : ℕ → 𝓞 F) : InCompact (fun n => (σ) (a n)) := by
  have c : IsCompact ((v.adicCompletionIntegers F).toSubring : Set K) :=
    isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v)
  exact ⟨_,c,fun n => HeightOneSpectrum.coe_algebraMap_mem (𝓞 F) F v (a n)⟩

include eq int in
theorem bounded_coordinates :
    InCompact (fun n : ℕ => (σ) (u^n).re) ∧ InCompact (fun n : ℕ => (σ) (u^n).im) := by
  choose a b x y using coefficients eq int
  simp only [x,y,map_add,map_mul]
  exact ⟨((bounded_integer v a).mul (InCompact.constant _)).add (bounded_integer v b),
    (bounded_integer v a).mul (InCompact.constant _)⟩

end
end ACSP.Arithmetic.Pell
