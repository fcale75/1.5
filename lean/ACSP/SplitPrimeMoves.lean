import ACSP.FixedPlaceDistance

/-! # Conjugation exchanges the primes over a split place -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum TwoLines.PrimeGenerator
open SquareClasses
variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]
local notation "E" => QuadraticAlgebra F d 0
local notation "ι" => algebraMap F (E)
local notation "N" => QuadraticAlgebra.norm (R := F) (a := d) (b := 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 (E))
local instance : NumberField E := NumberField.of_module_finite F E
variable {S : Set (HeightOneSpectrum (𝓞 F))}

theorem moved_of_square {v : Pl} {w : Pr} (over : w.under (𝓞 F) = v)
    (split : IsSquare (algebraMap F (v.adicCompletion F) d)) :
    conjugatePrime starRingAut w ≠ w := by
  subst v
  intro same
  let y := (QuadraticAlgebra.omega : E)
  let i := algebraMap (E) (w.adicCompletion (E))
  let σ : (E) ≃+* (E) := starRingAut
  have fix (x : F) : σ ((ι) x) = (ι) x := by
    change star ((ι) x) = _
    ext <;> simp
  have ne : σ y ≠ y := by
    intro h
    have a : (-1 : F) = 1 := congrArg QuadraticAlgebra.im h
    norm_num at a
  have sqy : y ^ 2 = (ι) d := by
    unfold y
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  obtain ⟨f,ct,base⟩ := Hermitian.PrimeTopology.extend_under (K := F) w
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp split
  have e : (i y)^2 = (f t)^2 := by rw [← map_pow,← map_pow,← ht,base,sqy]
  have hit : ∃ u, f u = i y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact ⟨t,h.symm⟩
    exact ⟨-t,by rw [map_neg,h]⟩
  obtain ⟨u,hu⟩ := hit
  have h := fixed_distance σ fix w same f ct base y u
  change ‖i (σ y) - f u‖ = ‖i y - f u‖ at h
  rw [hu,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at h
  exact ne (i.injective h)

end
end ACSP.QuadraticForms

