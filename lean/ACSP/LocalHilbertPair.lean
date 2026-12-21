import ACSP.HilbertPlaceTest

/-! # The binary norm test is a symmetric pairing at every finite place -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms
variable {K : Type} [Field K]

def pair (a b : Kˣ) : C2 := normSymbol a.val b

theorem pair_one (a b : Kˣ) : pair a b = 1 ↔ ∃ r s : K, r^2 - a.val*s^2 = b.val :=
  (normSymbol_one _ _).trans (binary_mem _ _)

theorem pair_change (a b t : Kˣ) : pair (a*t^2) b = pair a b := by
  apply (show ∀ x y : C2, (x = 1 ↔ y = 1) → x = y by decide)
  rw [pair_one,pair_one,Units.val_mul,Units.val_pow_eq_pow_val]
  constructor
  · rintro ⟨r,s,h⟩
    exact ⟨r,t.val*s,by rw [mul_pow,← mul_assoc,h]⟩
  rintro ⟨r,s,h⟩
  refine ⟨r,s/t.val,?_⟩
  rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ t.ne_zero,h]

theorem pair_symm [CharZero K] (a b : Kˣ) : pair a b = pair b a := by
  have flip (x y : Kˣ) (h : pair x y = 1) : pair y x = 1 := by
    obtain ⟨r,s,e⟩ := (pair_one _ _).mp h
    apply (pair_one _ _).mpr
    by_cases z : s = 0
    · apply hyperbolic_binary y.ne_zero
      exact (isSquare_iff_exists_sq _).mpr ⟨r,by simpa [z] using e.symm⟩
    refine ⟨r/s,1/s,?_⟩
    rw [← e]
    field_simp
    ring
  exact (show ∀ x y : C2, (x = 1 ↔ y = 1) → x = y by decide) _ _ ⟨flip a b,flip b a⟩

theorem pair_neg (a : Kˣ) : pair a (-a) = 1 :=
  (pair_one _ _).mpr ⟨0,1,by simp⟩

theorem pair_sum {a b : Kˣ} (h : a.val + b.val = 1) : pair a b = 1 :=
  (pair_one _ _).mpr ⟨1,1,by rw [one_pow,mul_one,sub_eq_iff_eq_add',h]⟩

class Bilinear (K : Type) [Field K] : Prop where
  right : ∀ a b c : Kˣ, pair a (b*c) = pair a b * pair a c

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles LocalGroups TwoLines
open scoped NumberField.AdeleRing
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem pair_character (v : Pl) (a : (Kᵥ v)ˣ) :
    ∃ χ : (Kᵥ v)ˣ →* C2, ∀ b, pair a b = χ b := by
  obtain ⟨d,_,h⟩ := positive_squares (Set.finite_singleton v) (atOnePlace v a)
  have t := h v (Set.mem_singleton v)
  rw [map_div,atOnePlace_same] at t
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp t
  have eq (b : (Kᵥ v)ˣ) : pair a b = pair (localization v d) b := by
    have e : a = localization v d * r^2 := by
      rw [mul_comm]
      exact (eq_div_iff_mul_eq'.mp hr.symm).symm
    rw [e,pair_change]
  by_cases sq : IsSquare d.val
  · refine ⟨1,fun b => (eq b).trans ((pair_one _ _).mpr ?_)⟩
    exact hyperbolic_binary (localization v d).ne_zero (sq.map (algebraMap F (Kᵥ v))) _
  obtain ⟨χ,_,ne,ker⟩ := norm_character sq
  refine ⟨χ.comp (atOnePlace v),fun b => (eq b).trans ?_⟩
  apply (show ∀ x y : C2, (x = 1 ↔ y = 1) → x = y by decide)
  exact (normSymbol_one _ _).trans (local_norm_kernel sq ker ne v b).symm

instance completionBilinear (v : Pl) : Bilinear (Kᵥ v) where
  right a b c := by
    obtain ⟨χ,h⟩ := pair_character v a
    rw [h,h,h,map_mul]

end
end ACSP.Kubota
