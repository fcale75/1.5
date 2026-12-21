import ACSP.AffineIsometry

/-!
# Polynomial entries on the affine line

Allow noncommutative coefficients. A polynomial in one ground-field
parameter is continuous at every completion and integral on integral
parameters outside finitely many places.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D E : Type} [Field F] [Ring D] [Algebra F D] [Ring E] [Algebra F E]

inductive PolynomialEntry : (F → D) → Prop
  | fixed (d : D) : PolynomialEntry (fun _ => d)
  | scalar : PolynomialEntry (fun t => algebraMap F D t)
  | add {f g : F → D} : PolynomialEntry f → PolynomialEntry g →
      PolynomialEntry (fun t => f t + g t)
  | mul {f g : F → D} : PolynomialEntry f → PolynomialEntry g →
      PolynomialEntry (fun t => f t * g t)

namespace PolynomialEntry

theorem sum {I : Type} (s : Finset I) (f : I → F → D) (h : ∀ i, PolynomialEntry (f i)) :
    PolynomialEntry (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixed _
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i).add ih

theorem map {f : F → D} (h : PolynomialEntry f) (φ : D →+* E)
    (sc : ∀ t, φ (algebraMap F D t) = algebraMap F E t) :
    PolynomialEntry (fun t => φ (f t)) := by
  induction h with
  | fixed => exact fixed _
  | scalar => simp only [sc]; exact scalar
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul _ _ a b => simp only [map_mul]; exact a.mul b

end PolynomialEntry

section
variable {L : Type} [NumberField F] [DivisionRing L] [StarRing L] [Algebra F L]
    (B : QuaternionModel F L) (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)

private theorem scalar_ct {P R : Type} [NontriviallyNormedField P] [NormedRing R]
    [NormedAlgebra P R] : Continuous (algebraMap P R) := continuous_algebraMap _ _

theorem PolynomialEntry.tendsto {f : F → L} (h : PolynomialEntry f) (a : F) :
    Tendsto (fun t => B.toLocal (σ) (f t)) (comap (σ) (𝓝 ((σ) a)))
      (𝓝 (B.toLocal (σ) (f a))) := by
  induction h with
  | fixed => exact tendsto_const_nhds
  | scalar =>
    simp only [B.local_scalar]
    have ct : Continuous (algebraMap K A) := scalar_ct (P := K) (R := A)
    exact (ct.tendsto _).comp tendsto_comap
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul _ _ a b => simp only [map_mul]; exact a.mul b

theorem PolynomialEntry.integral {f : F → L} (h : PolynomialEntry f) :
    ∀ᶠ w : Pl in cofinite, ∀ t : F,
      algebraMap F (w.adicCompletion F) t ∈ w.adicCompletionIntegers F →
      integralCoefficients B w (B.toLocal (algebraMap F (w.adicCompletion F)) (f t)) := by
  induction h with
  | fixed x =>
    filter_upwards [integral_rational B x] with w hw
    exact fun _ _ => hw
  | scalar =>
    filter_upwards with w
    intro t ht
    rw [B.local_scalar]
    exact integral_scalar B w ht
  | add _ _ a b =>
    filter_upwards [a,b] with w x y
    intro t ht
    rw [map_add]
    exact IntegralCoefficients.add B w _ (x t ht) _ (y t ht)
  | mul _ _ a b =>
    filter_upwards [a,b,IntegralCoefficients.ring_almost_everywhere B] with w x y m
    intro t ht
    rw [map_mul]
    exact m _ (x t ht) _ (y t ht)

end
end
end ACSP.Arithmetic
