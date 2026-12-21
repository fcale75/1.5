import ACSP.HeckeSubspace
import ACSP.NormSeparation

/-! # Consequences of a nonzero projection on a norm character -/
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

include inc in
omit [NumberField F] [Fintype (Classes Γ U.toSubgroup)] [CharZero K] in
theorem pull_translation (cp : IsCompact (U : Set L.H)) {a : L.H}
    (ha : a ∈ Subgroup.normalizer (V : Set L.H)) {b : K}
    (ev : ClassSet.translate K Γ V a x = b • x) :
    let q := wholeCoset cp a
    hecke K Γ U.toSubgroup q.S (x ∘ forgetLevel Γ U.toSubgroup V) =
      ((q.S.card : K)*b) • (x ∘ forgetLevel Γ U.toSubgroup V) := by
  intro q
  funext c
  rw [← out_eq' c,hecke_apply q.representatives,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,forgetLevel_mk inc]
  have term (d : L.H) (hd : d ∈ q.S) :
      (x ∘ forgetLevel Γ U.toSubgroup V) (DoubleCoset.mk Γ U.toSubgroup (c.out*d)) =
      b*x (DoubleCoset.mk Γ V c.out) := by
    obtain ⟨u,rfl⟩ := q.support hd
    have same : DoubleCoset.mk Γ V (c.out * u.val) = DoubleCoset.mk Γ V c.out :=
      (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,u.val,inc u.property,by simp⟩).symm
    rw [Function.comp_apply,forgetLevel_mk inc]
    change x (DoubleCoset.mk Γ V (c.out*(u.val*a))) = _
    rw [← mul_assoc,← translate_apply ha x,ev,same]
    rfl
  rw [Finset.sum_congr rfl term,Finset.sum_const,nsmul_eq_mul,mul_assoc]

include inc sq h nz in
theorem NormForm.same_eigen (q : HeckePlace U.toSubgroup) (rep : Representatives V q.S)
    {b : K} (ev : hecke K Γ V q.S x = b • x) :
    b = (q.S.card : K) * (χ (N.ν q.element)).val := by
  have e := h.coefficient_hecke q sq (x ∘ forgetLevel Γ U.toSubgroup V)
  rw [pull_hecke inc q.representatives rep,ev] at e
  have eq : (b • x) ∘ forgetLevel Γ U.toSubgroup V =
      b • (x ∘ forgetLevel Γ U.toSubgroup V) := rfl
  rw [eq,map_smul,smul_eq_mul] at e
  exact mul_right_cancel₀ nz e

include inc sq h nz in
theorem NormForm.fixed_translation (cp : IsCompact (U : Set L.H)) {a : L.H}
    (ha : a ∈ Subgroup.normalizer (V : Set L.H)) (one : N.ν a = 1) {b : K}
    (ev : ClassSet.translate K Γ V a x = b • x) :
    ClassSet.translate K Γ V a x = x := by
  let q := wholeCoset cp a
  have e := h.coefficient_hecke q sq (x ∘ forgetLevel Γ U.toSubgroup V)
  rw [pull_translation inc cp ha ev,map_smul,smul_eq_mul,show q.element = a from rfl,
    one,map_one,Units.val_one] at e
  have eq : b = 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.positive.ne') (mul_right_cancel₀ nz e)
  rw [ev,eq,one_smul]

end
end ACSP.LocalGroups

