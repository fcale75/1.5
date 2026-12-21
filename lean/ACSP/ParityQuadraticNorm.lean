import ACSP.NormComponent
import ACSP.ParitySigns
import ACSP.NormReciprocity

/-! # Trivial central character forces quadratic characters of the reduced norm

The coefficient is taken after pullback to the smaller open level.
Applying its Hecke eigenvalue identity to the coset of a scalar gives
the same constraint as at the larger level.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H} {V : Subgroup L.H}
    {K : Type} [Field K] [CharZero K] [Fintype (Classes Γ U.toSubgroup)]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K} {x : Classes Γ V → K}
    (inc : U.toSubgroup ≤ V) (sq : SquareFactors Γ) (h : NormForm N χ f)
    (nz : classCoefficient (U := U) f (x ∘ forgetLevel Γ U.toSubgroup V) ≠ 0)

include inc sq h nz in
theorem NormForm.level_trivial (cp : IsCompact (U : Set L.H)) {a : L.H} (ha : a ∈ V) :
    χ (N.ν a) = 1 := by
  let q := wholeCoset cp a
  have e := h.coefficient_hecke q sq (x ∘ forgetLevel Γ U.toSubgroup V)
  have norm : a ∈ Subgroup.normalizer (V : Set L.H) := Subgroup.le_normalizer ha
  have ev : ClassSet.translate K Γ V a x = (1 : K) • x := by
    rw [one_smul]
    funext c
    rw [← out_eq' c,translate_apply norm]
    apply congrArg x
    exact (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,a,ha,by simp⟩).symm
  rw [pull_translation inc cp norm ev,map_smul,smul_eq_mul,show q.element = a from rfl] at e
  exact Units.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.positive.ne') (mul_right_cancel₀ nz e)).symm

include sq h in
theorem NormForm.square_trivial {s : 𝔸ᶠ[F]ˣ →* L.H}
    (square : ∀ z, N.ν (s z) = z^2)
    {y : Classes Γ (withScalars s U.toSubgroup) → K}
    (proj : classCoefficient (U := U) f
      (y ∘ forgetLevel Γ U.toSubgroup (withScalars s U.toSubgroup)) ≠ 0)
    (cp : IsCompact (U : Set L.H)) (z : 𝔸ᶠ[F]ˣ) : χ z ^ 2 = 1 := by
  rw [← map_pow,← square]
  exact h.level_trivial le_sup_right sq proj cp
    ((show s.range ≤ withScalars s U.toSubgroup from le_sup_left) ⟨z,rfl⟩)

end
end ACSP.LocalGroups

namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

structure QuadraticInput (R : Reciprocity F) where
  artin : ∀ χ : 𝔸ᶠ[F]ˣ →* K₂ˣ, (∀ z, χ z ^ 2 = 1) → IsLocallyConstant χ →
    (∀ a : Fˣ, (∀ σ : F →+* ℝ, 0 < σ a.val) → χ ((data F).δ a) = 1) →
      ∃ η : Galois F →* K₂ˣ, IsLocallyConstant η ∧
        ∀ v : Pl, (∀ z, Supported v z → z ∈ (integral F).units → χ z = 1) →
          ∀ z, Uniformizer v z → η (R.frob v) = χ z
  cyclotomic : Galois F →* K₂ˣ
  continuous : Continuous fun g => (cyclotomic g).val
  good : ∀ v : Pl, AwayFromTwo v → (cyclotomic (R.frob v)).val = v.asIdeal.absNorm

def AbelianInput.quadratic {R : Reciprocity F} (A : AbelianInput R) : QuadraticInput R where
  artin χ sq lc pos := by
    have fin : (Set.range χ).Finite := by
      apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
      apply ((Set.finite_singleton (-1:K₂)).insert (1:K₂)).subset
      rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
      exact sq_eq_one_iff.mp (show (χ z).val ^ 2 = 1 from congrArg Units.val (sq z))
    obtain ⟨η,c,h⟩ := A.artin χ fin lc pos
    exact ⟨η,c,fun v u => (h v u).2⟩
  cyclotomic := A.cyclotomic
  continuous := A.continuous
  good v h := (A.good v h).2

end
end ACSP.FiniteIdeles
