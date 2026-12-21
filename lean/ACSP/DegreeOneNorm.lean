import ACSP.FixedPrimeDegree

/-! # A character trivial on norms is trivial at degree-one primes off the level -/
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


theorem norm_at_moved (unr : UnramifiedAway (E) S)
    (pr : PrincipalAway (primesAbove (E) S))
    {v : Pl} (out : v ∉ S)
    {w : Pr} (over : w.under (𝓞 F) = v) (moved : conjugatePrime starRingAut w ≠ w) (n : ℤ) :
    ∃ b : Fˣ, b ∈ binaryGroup d ∧ ord v b = n ∧ ∀ q ∉ S, q ≠ v → ord q b = 0 := by
  classical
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

theorem normRay.degree_one (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) (out : q ∉ S)
    {w : Pr} (over : w.under (𝓞 F) = q) (one : w.asIdeal.inertiaDeg (𝓞 F) = 1)
    {x : Ad} (supp : Supported q x) : x ∈ normRay d S := by
  have moved : conjugatePrime starRingAut w ≠ w := by
    intro h
    have := fixed_degree unr up out over h
    omega
  obtain ⟨a,ha,eq,away⟩ := norm_at_moved unr up out over moved (val q x).toAdd
  have pos : a ∈ positiveAtComplex d := positive_of_norm ha
  refine Subgroup.mem_sup.mpr ⟨_,⟨a,pos,rfl⟩,x / (data F).δ a,?_,mul_div_cancel _ _⟩
  constructor
  · intro v hv
    have hx : component v x = 1 := Units.ext (supp v (by rintro rfl; contradiction))
    rw [map_div,hx,one_div]
    apply (binaryGroup _).inv_mem
    exact (binary_class_mem _ _).mp (binary_map (algebraMap F (v.adicCompletion F)) d ((binary_class_mem _ _).mpr ha))
  intro v hv
  rw [map_div,div_eq_one]
  apply Eq.symm
  apply (agrees v a).trans
  by_cases ne : v = q
  · subst v
    exact congrArg Multiplicative.ofAdd eq
  rw [supp.outside v ne]
  exact (ord_eq v a).mp (away v hv ne)


end
end ACSP.QuadraticForms
