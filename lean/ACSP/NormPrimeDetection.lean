import ACSP.PositiveLocalSquares

/-! # A quadratic character of the norm quotient is detected outside any finite set -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

open LocalGroups

theorem exists_idele_uniformizer (v : Pl) : ∃ π : Ad, Uniformizer v π := by
  obtain ⟨u,hu⟩ := Standard.exists_uniformizer v
  refine ⟨atOnePlace v u,fun w ne => congrArg Units.val (atOnePlace_away _ _ _ ne),?_⟩
  rw [← component_val,atOnePlace_same,hu]

theorem normRay.detect {A : Type} [CommGroup A] {χ : Ad →* A}
    (pr : PrincipalAway S) (ker : normRay d S ≤ χ.ker) (ne : χ ≠ 1)
    {T : Set Pl} (sub : S ⊆ T) (fin : T.Finite) :
    ∃ v ∉ T, ∀ π, Uniformizer v π → χ π ≠ 1 := by
  by_contra! h
  apply ne
  ext x
  obtain ⟨a,pa,ap⟩ := positive_squares fin x
  let y₀ := x / (data F).δ a
  have roots (v : Pl) (hv : v ∈ T) : ∃ u : (K v)ˣ, component v y₀ = u^2 :=
    (isSquare_iff_exists_sq _).mp (ap v hv)
  choose! r hr using roots
  let w := prescribe fin.toFinset r
  let y := y₀ / w^2
  have clear (v : Pl) (hv : v ∈ T) : component v y = 1 := by
    have e : component v w = r v := prescribe_inside _ _ v (fin.mem_toFinset.mpr hv)
    unfold y
    rw [map_div,map_pow,e,hr v hv,div_self']
  have hw₂ : χ (w^2) = 1 := ker (normRay.squares d pr w)
  have ha : χ ((data F).δ a) = 1 := ker
    ((le_sup_left : (positiveAtComplex d).map (data F).δ ≤ normRay d S)
      ⟨a,fun σ _ => pa σ,rfl⟩)
  have bad := (eventually_cofinite.mp (support y)).sdiff (t := T)
  let B := bad.toFinset
  have outside {v} (hv : v ∈ B) : v ∉ T := (bad.mem_toFinset.mp hv).2
  choose! π hp he using h
  let z := ∏ v ∈ B, (π v) ^ (val v y).toAdd
  have hz : χ z = 1 := by
    unfold z
    rw [map_prod]
    exact Finset.prod_eq_one fun v hv => by rw [map_zpow,he v (outside hv),one_zpow]
  have mem : y*z ∈ normLevel d S := by
    constructor
    · intro v hv
      have e : component v z = 1 := by
        unfold z
        rw [map_prod]
        apply Finset.prod_eq_one
        intro w hw
        have vne : v ≠ w := by rintro rfl; exact outside hw (sub hv)
        have eq : component v (π w) = 1 := Units.ext ((hp w (outside hw)).1 v vne)
        rw [map_zpow,eq,one_zpow]
      rw [map_mul,e,mul_one]
      rw [clear v (sub hv)]
      exact Subgroup.one_mem _
    intro v hv
    rw [map_mul]
    have off (w) (hw : w ∈ B) (n : w ≠ v) : val v ((π w) ^ (val w y).toAdd) = 1 := by
      rw [map_zpow,(hp w (outside hw)).1.outside v n.symm,one_zpow]
    unfold z
    rw [map_prod]
    by_cases vb : v ∈ B
    · rw [Finset.prod_eq_single_of_mem v vb off,map_zpow,(hp v (outside vb)).value,
        ← ofAdd_zsmul]
      apply Multiplicative.toAdd.injective
      simp
    have eq : val v y = 1 := by
      by_contra badv
      by_cases vt : v ∈ T
      · apply badv
        apply WithZero.coe_injective
        rw [coe_val,← component_val,clear v vt,Units.val_one,map_one,WithZero.coe_one]
      exact vb (bad.mem_toFinset.mpr ⟨badv,vt⟩)
    rw [Finset.prod_eq_one (fun w hw => off w hw (by rintro rfl; contradiction)),eq,one_mul]
  have hm : χ (y*z) = 1 := ker ((le_sup_right : normLevel d S ≤ normRay d S) mem)
  unfold y y₀ at hm
  rwa [map_mul,hz,mul_one,map_div,hw₂,div_one,map_div,ha,div_one] at hm

end
end ACSP.QuadraticForms
