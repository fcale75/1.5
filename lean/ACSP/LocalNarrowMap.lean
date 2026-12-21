import ACSP.SquareTestsAway

/-! # Embedding the local square classes in a sufficiently large narrow quotient -/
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
 {q : HeightOneSpectrum (𝓞 F)}
open LocalGroups TwoLines

theorem supported_single (q : Pl) (x : (Kᵥ q)ˣ) : Supported q (atOnePlace q x) :=
  fun v ne => congrArg Units.val (atOnePlace_away q x v ne)

def localNarrow (hq : q ∈ S) : Classes (Kᵥ q) →* NarrowClasses S :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (narrowSquares S)).comp (atOnePlace q)) (by
    rintro _ ⟨x,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    apply (le_sup_right : normLevel 0 S ≤ narrowSquares S)
    constructor
    · intro v _
      change component v (atOnePlace q (x^2)) ∈ _
      rw [map_zero,zero_binary,map_pow,map_pow,Units.val_pow_eq_pow_val]
      exact IsSquare.sq _
    intro v hv
    exact (supported_single q _).outside v (fun e => hv (e.symm ▸ hq)))

theorem localNarrow_injective (hq : q ∈ S) (tests : TestsOff q S) :
    Function.Injective (localNarrow hq) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ z
  intro h
  have mem : atOnePlace q x ∈ narrowSquares S := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨_,⟨a,_,rfl⟩,y,hy,e⟩ := Subgroup.mem_sup.mp mem
  have m : a ∈ sUnits S := by
    intro v hv
    have eq := (supported_single q x).outside v (fun d => hv (d.symm ▸ hq))
    rw [← e,map_mul,hy.2 v hv,mul_one] at eq
    exact (agrees v a).symm.trans eq
  have sq (v : Pl) (hv : v ∈ S) : IsSquare (component v y) := by
    have t := hy.1 v hv
    rwa [map_zero,zero_binary,← units_square_iff] at t
  have eq (v : Pl) : localization v a * component v y = component v (atOnePlace q x) := by
    rw [← e,map_mul]
    rfl
  have ha : IsSquare a := by
    apply tests.unit ⟨a,m⟩
    intro v hv ne
    have t := eq v
    rw [atOnePlace_away q x v ne,mul_eq_one_iff_eq_inv] at t
    exact t.symm ▸ (sq v hv).inv
  have t := eq q
  rw [atOnePlace_same] at t
  apply (class_one _).mpr
  rw [← t]
  exact (units_square_iff _).mp ((ha.map (localization q)).mul (sq q hq))

end
end ACSP.QuadraticForms
