import ACSP.SplitPrimeMoves

/-! # Removing one split prime from the support of an element -/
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

open Filter

/-- A prescribed valuation at one split place, with zero valuations at
the other places outside S, can be achieved by a global norm. -/
theorem norm_at_split (unr : UnramifiedAway (E) S)
    (pr : PrincipalAway (primesAbove (E) S))
    {v : Pl} (out : v ∉ S) (split : IsSquare (algebraMap F (v.adicCompletion F) d)) (n : ℤ) :
    ∃ b : Fˣ, b ∈ binaryGroup d ∧ ord v b = n ∧ ∀ q ∉ S, q ≠ v → ord q b = 0 := by
  classical
  obtain ⟨w,over⟩ := above (L := E) v
  have moved := moved_of_square over split
  let m := fun r : Pr => if r = w then n else 0
  have fin : ∀ᶠ r in cofinite, m r = 0 := by
    filter_upwards [(Set.finite_singleton w).compl_mem_cofinite] with r hr
    simp [m,show r ≠ w from hr]
  obtain ⟨y,hy⟩ := pr m fin
  have away (r : Pr) (hr : r.under (𝓞 F) ∉ S) (h : r ≠ w) :
      ord r y = 0 := by rw [hy r hr]; simp [m,h]
  have hw : w.under (𝓞 F) ∉ S := over.symm ▸ out
  refine ⟨Units.map (N) y,⟨y,rfl⟩,?_,?_⟩
  · rw [quadratic_ord over (unr w hw),away _ (by rw [conjugate_under]; exact hw) moved,
      add_zero,hy w hw]
    simp [m]
  intro q hq ne
  obtain ⟨r,hr⟩ := above (L := E) q
  have off : r.under (𝓞 F) ∉ S := hr.symm ▸ hq
  have eq : (conjugatePrime starRingAut r).under (𝓞 F) = q := (conjugate_under r).trans hr
  have diff (z : Pr) (e : z.under (𝓞 F) = q) : z ≠ w :=
    fun h => ne (by rw [← e,h,over])
  rw [quadratic_ord hr (unr r off),away r off (diff r hr),
    away _ (by rw [eq]; exact hq) (diff _ eq),add_zero]

theorem remove_split (unr : UnramifiedAway (E) S)
    (pr : PrincipalAway (primesAbove (E) S))
    {v : Pl} (out : v ∉ S) (split : IsSquare (algebraMap F (v.adicCompletion F) d))
    (a : Fˣ) (support : ∀ q ∉ S, q ≠ v → ord q a = 0) :
    ∃ u : sUnits S, a / u.val ∈ binaryGroup d := by
  obtain ⟨b,hb,e,off⟩ := norm_at_split unr pr out split (ord v a)
  have mem : a / b ∈ sUnits S := by
    apply (sUnits_iff _ _).mpr
    intro q hq
    have eq : ord q b = ord q a := by
      by_cases h : q = v
      · exact h.symm ▸ e
      exact (off q hq h).trans (support q hq h).symm
    unfold ord at eq ⊢
    rw [map_div,toAdd_div,eq,sub_self]
  exact ⟨⟨_,mem⟩,by change a / (a / b) ∈ _; rwa [div_div_cancel]⟩

end
end ACSP.QuadraticForms

