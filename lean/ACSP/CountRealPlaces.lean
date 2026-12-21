import ACSP.CountSplitPlaces

/-! # Real places in the quadratic extension -/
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

open InfinitePlace

theorem real_card (K : Type) [Field K] [NumberField K] :
    Nat.card (K →+* ℝ) = nrRealPlaces K := by
  classical
  let f : (K →+* ℝ) → {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} := fun σ =>
    ⟨Complex.ofRealHom.comp σ,ComplexEmbedding.isReal_iff.mpr
      (RingHom.ext fun x => Complex.conj_ofReal (σ x))⟩
  have bij : Function.Bijective f := by
    constructor
    · intro σ τ h
      exact RingHom.ext fun x => Complex.ofReal_injective
        (congrArg (fun y => (y : {φ : K →+* ℂ // ComplexEmbedding.IsReal φ}).val x) h)
    rintro ⟨φ,r⟩
    exact ⟨r.embedding,Subtype.ext (RingHom.ext fun x => r.coe_embedding_apply x)⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,card_real_embeddings]

def negative (d : F) := {σ : F →+* ℝ | σ d < 0}

omit [NumberField F] [Fact (∀ r : F, r^2 ≠ d+0*r)] in
theorem real_pair (σ : F →+* ℝ) (h : 0 < σ d) :
    ∃ y z : (E) →+* ℝ, y.comp (ι) = σ ∧ z.comp (ι) = σ ∧ y ≠ z := by
  let _ := σ.toAlgebra
  let t := Real.sqrt (σ d)
  have sq : t*t = d • (1:ℝ) + (0:F) • t := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one]
    exact Real.mul_self_sqrt h.le
  have neg : (-t)*(-t) = d • (1:ℝ) + (0:F) • (-t) := by
    rw [neg_mul_neg,sq,zero_smul,zero_smul]
  let y : (E) →ₐ[F] ℝ := QuadraticAlgebra.lift ⟨t,sq⟩
  let z : (E) →ₐ[F] ℝ := QuadraticAlgebra.lift ⟨-t,neg⟩
  refine ⟨y.toRingHom,z.toRingHom,RingHom.ext y.commutes,RingHom.ext z.commutes,?_⟩
  intro e
  have eq : y = z := AlgHom.ext (fun x => DFunLike.congr_fun e x)
  have same : t = -t := congrArg Subtype.val (QuadraticAlgebra.lift.injective eq)
  have pos : 0 < t := Real.sqrt_pos.2 h
  exact (neg_lt_self pos).ne same.symm

theorem arch_place_bound :
    2 * Nat.card (InfinitePlace F) ≤ (negative d).ncard + Nat.card (InfinitePlace (E)) := by
  have nd : d ≠ 0 := fun z => (Fact.out : ∀ r : F, r^2 ≠ d+0*r) 0 (by simp [z])
  have lifts : 2 * Nat.card ((negative d)ᶜ : Set (F →+* ℝ)) ≤ Nat.card ((E) →+* ℝ) := by
    apply two_lifts (i := fun σ : ((negative d)ᶜ : Set (F →+* ℝ)) => σ.val)
      Subtype.val_injective (fun y : (E) →+* ℝ => y.comp (ι))
    intro σ
    have nn : 0 ≤ σ.val d := not_lt.mp σ.property
    exact real_pair σ.val (lt_of_le_of_ne nn ((map_ne_zero _).mpr nd).symm)
  have split := Set.ncard_add_ncard_compl (negative d)
  rw [real_card] at split
  rw [Nat.card_coe_set_eq,real_card] at lifts
  have deg := Module.finrank_mul_finrank ℚ F (E)
  rw [QuadraticAlgebra.finrank_eq_two,← card_add_two_mul_card_eq_rank,
    ← card_add_two_mul_card_eq_rank] at deg
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    card_eq_nrRealPlaces_add_nrComplexPlaces,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

end
end ACSP.QuadraticForms

