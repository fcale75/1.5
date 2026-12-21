import ACSP.RayLatticeLimit
import ACSP.SplitPrimeMass

/-! # A prime fixed by conjugation has residue degree two away from ramification -/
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

open Filter FiniteIdeles Hecke
open scoped NumberField.AdeleRing Classical
local notation "Ad" => 𝔸ᶠ[F]ˣ


theorem fixed_degree (unr : UnramifiedAway (E) S)
    (pr : PrincipalAway (primesAbove (E) S)) {v : Pl} (out : v ∉ S)
    {w : Pr} (over : w.under (𝓞 F) = v) (fixed : conjugatePrime starRingAut w = w) :
    w.asIdeal.inertiaDeg (𝓞 F) = 2 := by
  let m := fun r : Pr => if r = w then (1 : ℤ) else 0
  have fin : ∀ᶠ r in cofinite, m r = 0 := by
    filter_upwards [(Set.finite_singleton w).compl_mem_cofinite] with r hr
    simp [m,show r ≠ w from hr]
  obtain ⟨y,hy⟩ := pr m fin
  have away (r : Pr) (hr : r.under (𝓞 F) ∉ S) (h : r ≠ w) :
      ord r y = 0 := by rw [hy r hr]; simp [m,h]
  have hw : w.under (𝓞 F) ∉ S := over.symm ▸ out
  have two : ord v (Units.map (N) y) = 2 := by
    rw [quadratic_ord over (unr w hw),fixed,hy w hw]
    norm_num [m]
  have single (r : Pr) (hr : r.under (𝓞 F) = v) : r = w := by
    by_contra ne
    have off : r.under (𝓞 F) ∉ S := hr.symm ▸ out
    have ho : (conjugatePrime starRingAut r).under (𝓞 F) ∉ S := by
      rw [conjugate_under]; exact off
    rw [quadratic_ord hr (unr r off),away r off ne,zero_add,hy _ ho] at two
    unfold m at two
    split at two <;> contradiction
  have deg : Module.finrank F (E) = 2 := QuadraticAlgebra.finrank_eq_two d 0
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 (E)) (E),
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal] at deg
  let e := PrimeSeries.aboveEquiv (L := E) v
  let t := e ⟨w,over⟩
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)] at deg
  · change w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 2 at deg
    rwa [unr w hw,one_mul] at deg
  intro z _ ne
  exfalso
  apply ne
  exact (e.symm_apply_eq.mp (Subtype.ext (single _ (e.symm z).property)))

end
end ACSP.QuadraticForms
