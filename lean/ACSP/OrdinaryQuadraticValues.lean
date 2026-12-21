import ACSP.QuadraticApproximation
import ACSP.FourQuadraticValue
import ACSP.BinaryStandard

/-! # Binary and ternary forms at the primes with unit coefficients -/
namespace ACSP.QuadraticForms
open Filter NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing Classical
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ι" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

open Arithmetic.FiniteQuaternions

theorem ordinary {a : F} (na : a ≠ 0) : ∀ᶠ v : Pl in cofinite, UnitAt v ((ι v) a) := by
  filter_upwards [integral_both a] with v h
  exact ⟨h.1,h.2,(map_ne_zero _).mpr na⟩

theorem two_units {v : Pl} (odd : UnitAt v 2) {a b x : K v}
    (ha : UnitAt v a) (hb : UnitAt v b) (hx : UnitAt v x) : Two a b x := by
  let O := v.adicCompletionIntegers F
  have unit {y z : K v} (hy : UnitAt v y) (hz : UnitAt v z) : UnitAt v (y/z) :=
    ⟨by rw [div_eq_mul_inv]; exact O.mul_mem _ _ hy.1 hz.2.1,
     by rw [inv_div,div_eq_mul_inv]; exact O.mul_mem _ _ hz.1 hy.2.1,
     div_ne_zero hy.2.2 hz.2.2⟩
  have n : UnitAt v (-b) :=
    ⟨O.neg_mem _ hb.1,by rw [inv_neg]; exact O.neg_mem _ hb.2.1,neg_ne_zero.mpr hb.2.2⟩
  have u := unit n ha
  have w := unit hx ha
  obtain ⟨r,_,s,_,h⟩ := root_pair v u.1 w.1 u.2.1 w.2.1 odd.2.1 u.2.2 w.2.2
  refine ⟨r,s,?_⟩
  have na := ha.2.2
  field_simp at h
  linear_combination h

theorem usually_two {a b : F} (na : a ≠ 0) (nb : b ≠ 0) :
    ∀ᶠ v : Pl in cofinite, ∀ x, UnitAt v x → Two ((ι v) a) ((ι v) b) x := by
  filter_upwards [ordinary (two_ne_zero : (2:F) ≠ 0),ordinary na,ordinary nb] with v h f g
  rw [map_ofNat] at h
  exact fun _ => two_units h f g

theorem usually_three {a b c : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) :
    ∀ᶠ v : Pl in cofinite, ∀ x, Three ((ι v) a) ((ι v) b) ((ι v) c) x := by
  filter_upwards [usually_two na nb,ordinary (neg_ne_zero.mpr nc)] with v h u
  rw [map_neg] at u
  exact (h _ u).universal (map_ne_zero _ |>.mpr nc)

end
end ACSP.QuadraticForms

