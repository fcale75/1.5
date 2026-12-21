import ACSP.NormAwayOne

/-! # The exact kernel of the local restriction of a quadratic character -/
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

variable {d : F} {χ : 𝔸ᶠ[F]ˣ →* C2}

theorem local_norm_kernel (ns : ¬ IsSquare d) (ker : globalNormSubgroup d ≤ χ.ker)
    (ne : χ ≠ 1) (q : Pl) (x : (Kᵥ q)ˣ) :
    χ (atOnePlace q x) = 1 ↔ x ∈ binaryGroup ((ιᵥ q) d) := by
  rw [← MonoidHom.mem_ker,← globalNormSubgroup.kernel ns ne ker]
  constructor
  · intro mem
    have nd : d ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
    by_cases sq : IsSquare ((ιᵥ q) d)
    · have : CharZero (Kᵥ q) := (RingHom.charZero_iff (ιᵥ q).injective).mp inferInstance
      exact (binary_mem _ _).mpr (hyperbolic_binary ((map_ne_zero _).mpr nd) sq _)
    obtain ⟨_,⟨a,pos,rfl⟩,y,hy,e⟩ := Subgroup.mem_sup.mp mem
    have eq (v : Pl) : localization v a * component v y = component v (atOnePlace q x) := by
      rw [← e,map_mul]
      rfl
    have ha : a ∈ binaryGroup d := by
      refine norm_away_one sq a pos ?_
      intro v diff
      have t := eq v
      rw [atOnePlace_away q x v diff,mul_eq_one_iff_eq_inv] at t
      rw [t]
      exact (binaryGroup _).inv_mem (hy v)
    have local_a : localization q a ∈ binaryGroup ((ιᵥ q) d) := by
      obtain ⟨r,s,h⟩ := (binary_mem _ _).mp ha
      refine (binary_mem _ _).mpr ⟨(ιᵥ q) r,(ιᵥ q) s,?_⟩
      rw [← map_pow,← map_pow,← map_mul,← map_sub,h]
      rfl
    have t := eq q
    rw [atOnePlace_same] at t
    rw [← t]
    exact (binaryGroup _).mul_mem local_a (hy q)
  intro h
  apply (le_sup_right : everywhereNorm d ≤ globalNormSubgroup d)
  intro v
  by_cases e : v = q
  · subst v
    rwa [atOnePlace_same]
  rw [atOnePlace_away q x v e]
  exact Subgroup.one_mem _

theorem local_norm_nontrivial (ns : ¬ IsSquare d) (ker : globalNormSubgroup d ≤ χ.ker)
    (ne : χ ≠ 1) (q : Pl) :
    (∃ x : (Kᵥ q)ˣ, χ (atOnePlace q x) ≠ 1) ↔ ¬ IsSquare ((ιᵥ q) d) := by
  refine ⟨?_,norm_detects ns ker ne⟩
  rintro ⟨x,h⟩ sq
  exact h (ker (split_supported (d := d) (fun e => ns (e.symm ▸ IsSquare.zero)) sq (supported_single q x)))

end
end ACSP.QuadraticForms
