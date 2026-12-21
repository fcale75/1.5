import ACSP.RealNarrowMap

/-! # The finite part of the Hilbert product formula -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιᵥ" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))}
open LocalGroups TwoLines

def normSymbol {L : Type} [Field L] (d : L) (x : Lˣ) : C2 :=
  if x ∈ binaryGroup d then 1 else negativeSign

theorem normSymbol_one {L : Type} [Field L] (d : L) (x : Lˣ) :
    normSymbol d x = 1 ↔ x ∈ binaryGroup d := by
  unfold normSymbol
  split <;> simp [*,negativeSign_ne]

def finiteHilbert (v : Pl) (d : Fˣ) (x : Ad) : C2 :=
  normSymbol ((ιᵥ v) d.val) (component v x)

theorem finiteHilbert_support (d : Fˣ) (x : Ad) :
    (Function.mulSupport (fun v => finiteHilbert v d x)).Finite := by
  suffices h : ∀ᶠ v in cofinite, finiteHilbert v d x = 1 from eventually_cofinite.mp h
  filter_upwards [good_norm_places d.ne_zero,FiniteIdeles.support x] with v h k
  exact (normSymbol_one _ _).mpr (binary_good_unit h.1 h.2 k)

theorem finite_norm_product {χ : 𝔸ᶠ[F]ˣ →* C2} {d : Fˣ} (ns : ¬ IsSquare d.val)
    (ker : globalNormSubgroup d.val ≤ χ.ker) (ne : χ ≠ 1) (x : Ad) :
    χ x = ∏ᶠ v : Pl, finiteHilbert v d x := by
  have fin := finiteHilbert_support d x
  let T := fin.toFinset
  let y := prescribe T (fun v => component v x)
  have sub : Function.mulSupport (fun v => finiteHilbert v d x) ⊆ (↑T : Set Pl) :=
    fun _ h => fin.mem_toFinset.mpr h
  have mem : x / y ∈ everywhereNorm d.val := by
    intro v
    rw [map_div]
    by_cases hv : v ∈ T
    · rw [show component v y = component v x from prescribe_inside _ _ v hv,div_self']
      exact Subgroup.one_mem _
    have e : component v y = 1 := by
      unfold y prescribe
      rw [map_prod]
      exact Finset.prod_eq_one fun w hw => atOnePlace_away _ _ _ (by rintro rfl; contradiction)
    rw [e,div_one]
    apply (normSymbol_one _ _).mp
    exact not_not.mp (mt (@sub v) hv)
  have h : χ (x/y) = 1 :=
    ker ((le_sup_right : everywhereNorm d.val ≤ globalNormSubgroup d.val) mem)
  rw [map_div,div_eq_one] at h
  rw [h,finprod_eq_prod_of_mulSupport_subset _ sub]
  unfold y prescribe
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro v _
  apply (show ∀ r s : C2, (r = 1 ↔ s = 1) → r = s by decide)
  exact (local_norm_kernel ns ker ne v _).trans (normSymbol_one _ _).symm

end
end ACSP.QuadraticForms
