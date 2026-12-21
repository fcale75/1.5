import ACSP.FiniteNormProduct
import ACSP.RealNormProduct

/-! # Hilbert reciprocity over a number field

The symbol is defined by the norm equation. The product over finite
places equals the product over real embeddings. Complex places contribute 1.
-/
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

def hilbertAt (v : Pl) (d a : Fˣ) : C2 := finiteHilbert v d ((data F).δ a)

theorem hilbertAt_one (v : Pl) (d a : Fˣ) :
    hilbertAt v d a = 1 ↔ ∃ r s : Kᵥ v, r^2 - (ιᵥ v) d.val * s^2 = (ιᵥ v) a.val :=
  (normSymbol_one _ _).trans (binary_mem _ _)

theorem hilbert_reciprocity (d a : Fˣ) :
    (∏ᶠ v : Pl, hilbertAt v d a) = ∏ᶠ σ : F →+* ℝ, realHilbert σ d a := by
  by_cases sq : IsSquare d.val
  · have finite (v : Pl) : hilbertAt v d a = 1 := by
      have : CharZero (Kᵥ v) := (RingHom.charZero_iff (ιᵥ v).injective).mp inferInstance
      exact (hilbertAt_one v d a).mpr (hyperbolic_binary
        ((map_ne_zero _).mpr d.ne_zero) (sq.map (ιᵥ v)) _)
    have real (σ : F →+* ℝ) : realHilbert σ d a = 1 := by
      obtain ⟨w,h⟩ := sq.map σ
      rw [realHilbert_value,ite_eq_right]
      exact fun e => (not_lt.mpr (mul_self_nonneg w)) (h ▸ e.1)
    exact (finprod_eq_one_of_forall_eq_one finite).trans
      (finprod_eq_one_of_forall_eq_one real).symm
  obtain ⟨χ,_,ne,ker⟩ := norm_character sq
  exact (finite_norm_product sq ker ne _).symm.trans (real_norm_product sq ker ne a)

theorem hilbert_cancellation {I : Type} [Fintype I] (d a : I → Fˣ)
    (real : ∀ σ : F →+* ℝ, ∏ i, realHilbert σ (d i) (a i) = 1) :
    (∏ᶠ v : Pl, ∏ i, hilbertAt v (d i) (a i)) = 1 := by
  let _ := Fintype.ofFinite (F →+* ℝ)
  have ev : ∀ᶠ v : Pl in cofinite, ∀ i, hilbertAt v (d i) (a i) = 1 :=
    eventually_all.mpr fun i => eventually_cofinite.mpr
      (finiteHilbert_support (d i) ((data F).δ (a i)))
  have fin := eventually_cofinite.mp ev
  let T := fin.toFinset
  have away (v : Pl) (hv : v ∉ T) : ∀ i, hilbertAt v (d i) (a i) = 1 :=
    not_not.mp (mt fin.mem_toFinset.mpr hv)
  have sub : Function.mulSupport (fun v => ∏ i, hilbertAt v (d i) (a i)) ⊆ (↑T : Set Pl) := by
    intro v h
    by_contra hv
    exact h (Finset.prod_eq_one fun i _ => away v hv i)
  have onT (i : I) : (∏ v ∈ T, hilbertAt v (d i) (a i)) =
      ∏ σ : F →+* ℝ, realHilbert σ (d i) (a i) := by
    rw [← finprod_eq_prod_of_fintype,← hilbert_reciprocity]
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro v h
    by_contra hv
    exact h (away v hv i)
  rw [finprod_eq_prod_of_mulSupport_subset _ sub,Finset.prod_comm,
    Finset.prod_congr rfl (fun i _ => onT i),Finset.prod_comm]
  exact Finset.prod_eq_one fun σ _ => real σ

end
end ACSP.QuadraticForms
