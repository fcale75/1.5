import ACSP.SelmerExtension

/-! # The norm on classes of even valuation away from S -/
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

omit [NumberField F] in
theorem conjugate_under (w : Pr) :
    (conjugatePrime starRingAut w).under (𝓞 F) = w.under (𝓞 F) := by
  apply under_conjugate
  intro a
  change star ((ι) a) = _
  ext <;> simp

theorem quadratic_ord {w : Pr} {v : Pl} (over : w.under (𝓞 F) = v)
    (unr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : (E)ˣ) :
    ord v (Units.map (N) y) = ord w y + ord (conjugatePrime starRingAut w) y := by
  rw [← ord_under over unr,← conjugate_ord]
  have eq : Units.map (ι).toMonoidHom (Units.map (N) y) =
      y * Units.map starRingAut.toMonoidHom y :=
    Units.ext (QuadraticAlgebra.algebraMap_norm_eq_mul_star y.val)
  rw [eq]
  unfold ord
  rw [map_mul,toAdd_mul]

theorem selmer_norm (unr : UnramifiedAway (E) S) :
    ∀ y ∈ selmer (primesAbove (E) S), classNorm d y ∈ selmer S := by
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ y
  have h := (selmer_mem x (primesAbove (E) S)).mp hy
  apply (selmer_mem (Units.map (N) x) S).mpr
  intro v hv
  obtain ⟨w,ew⟩ := above (L := E) v
  have out : w.under (𝓞 F) ∉ S := ew.symm ▸ hv
  change Even (ord v (Units.map (N) x))
  rw [quadratic_ord ew (unr w out)]
  have other : (conjugatePrime starRingAut w).under (𝓞 F) ∉ S := by
    rw [conjugate_under]; exact out
  exact (h w out).add (h _ other)

end
end ACSP.QuadraticForms

