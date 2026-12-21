import ACSP.NormEigenvalue
import ACSP.HeckeMass

/-!
# Weighted coefficient of a norm character

For g = χ ∘ nr the coefficient of g in f is the weighted average of
f/g. Applied after a double coset it picks up the scalar by which
the double coset acts on g.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {K : Type} [Field K] [CharZero K] [Fintype (Classes Γ U.toSubgroup)]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K}

def classCoefficient (g : Classes Γ U.toSubgroup → K) :
    (Classes Γ U.toSubgroup → K) →ₗ[K] K where
  toFun x := mass K Γ U.toSubgroup (x / g) / mass K Γ U.toSubgroup 1
  map_add' x y := by
    have e : (x+y)/g = x/g + y/g := funext fun i => add_div (x i) (y i) (g i)
    rw [e,map_add,add_div]
  map_smul' a x := by
    rw [smul_div_assoc,map_smul,RingHom.id_apply,smul_div_assoc]

namespace NormForm
variable (q : HeckePlace U.toSubgroup) (h : NormForm N χ f)
include h

omit [Fintype (Classes Γ U.toSubgroup)] [CharZero K] in
theorem twisted (x : Classes Γ U.toSubgroup → K) :
    hecke K Γ U.toSubgroup q.S x / f =
      (χ (N.ν q.element)).val • hecke K Γ U.toSubgroup q.S (x / f) := by
  funext c
  rw [← out_eq' c,Pi.div_apply,hecke_apply q.representatives,Pi.smul_apply,smul_eq_mul,
    hecke_apply q.representatives,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Pi.div_apply,h.term q c.out d hd,div_mul_eq_div_div,mul_div_cancel₀ _ (χ _).ne_zero]

include q in
theorem coefficient : classCoefficient (U := U) f f = 1 := by
  have e : f / f = 1 := by
    funext i
    rw [← out_eq' i,Pi.div_apply,h,div_self (χ _).ne_zero]
    rfl
  change mass K Γ U.toSubgroup (f / f) / mass K Γ U.toSubgroup 1 = 1
  rw [e,div_self (q.mass_ne (Γ := Γ))]

theorem coefficient_hecke (sq : SquareFactors Γ) (x : Classes Γ U.toSubgroup → K) :
    classCoefficient (U := U) f (hecke K Γ U.toSubgroup q.S x) =
      ((q.S.card : K) * (χ (N.ν q.element)).val) * classCoefficient (U := U) f x := by
  simp only [classCoefficient,LinearMap.coe_mk,AddHom.coe_mk,h.twisted q,map_smul,
    q.mass_hecke sq,smul_eq_mul]
  ring

end NormForm
end
end ACSP.LocalGroups
