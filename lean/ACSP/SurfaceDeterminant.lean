import ACSP.PrincipalTorsion
import ACSP.UnitaryRoots
import ACSP.IdeleUnits

/-!
# The multiplier and determinant on the identity component

At a compact open level the rational multiplier and determinant give
global units. The multiplier belongs to the rational field. Its order
divides two. After removing it the determinant has relative norm one.
The congruence at the split prime excludes all nonidentity roots of unity.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section

theorem compact_integral {K A : Type} [Field K] [NumberField K]
    [Group A] [TopologicalSpace A]
    (ν : A →* 𝔸ᶠ[K]ˣ) (ct : Continuous ν)
    {U : Subgroup A} (cp : IsCompact (U : Set A))
    {x : Kˣ} (inU : (FiniteIdeles.data K).δ x ∈ U.map ν) : IsIntegral ℤ x.val := by
  obtain ⟨u,rfl⟩ := unit_of_compact ct cp inU
  exact u.val.isIntegral_coe

theorem rational_square {x : ℚˣ} (int : IsIntegral ℤ x.val) (inv : IsIntegral ℤ x.inv) :
    x.val^2 = 1 := by
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp inv
  have ab : a*b = 1 := by
    apply (algebraMap ℤ ℚ).injective_int
    rw [map_mul,ha,hb,map_one,x.val_inv]
  have unit : IsUnit a := ⟨⟨a,b,ab,(mul_comm b a).trans ab⟩,rfl⟩
  rw [← ha]
  rcases Int.isUnit_iff.mp unit with h|h <;> simp [h]

variable {t q : ℕ} [Fact t.Prime] {I : Type}

/-- Full principal level, including the multiplier direction. -/
def Deep (q : ℕ) (g : GroupAt ℚ_[t] I) : Prop :=
  (∃ x : PadicInt.subring t,
    g.1.val = (PadicInt.subring t).subtype (1 + (t:PadicInt.subring t)^(2*q+2) * x)) ∧
    ∀ i, ∃ X : Mat (PadicInt.subring t), (g.2 i).val = entry ((t:PadicInt.subring t)^(2*q+2)) X

variable {g : GroupAt ℚ_[t] I}

theorem Deep.multiplier (deep : Deep q g) {μ : ℚˣ}
    (integral : IsIntegral ℤ μ.val) (inv : IsIntegral ℤ μ.inv)
    (at_t : g.1.val = algebraMap ℚ ℚ_[t] μ.val) :
    μ = 1 ∧ g ∈ P t I (2*q+1) := by
  let O := PadicInt.subring t
  obtain ⟨x,h⟩ := deep.1
  have e : g.1.val^2 = 1 := by rw [at_t,← map_pow,rational_square integral inv,map_one]
  have one : g.1.val = 1 := by
    rw [h,← map_pow,← map_one O.subtype,O.subtype_injective.eq_iff] at e
    rw [h,← map_one O.subtype,O.subtype_injective.eq_iff]
    apply torsion_scalar _ (by decide : 0 < 2) e
    refine ⟨(t:O)^(2*q) * x,?_⟩
    rw [pow_add,mul_comm _ ((t:O)^2),mul_assoc]
  refine ⟨Units.ext ?_,Units.ext one,deep.2⟩
  apply (algebraMap ℚ ℚ_[t]).injective
  rw [← at_t,one,Units.val_one,map_one]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "K" => QuadraticAlgebra F a 0

omit [NumberField F] [IsTotallyReal F] in
theorem determinant_norm {M H : Mat K} (nd : H.det ≠ 0)
    (isom : Mᵀ * H * (starRingEnd K).mapMatrix M = H) :
    M.det * star M.det = 1 := by
  have e := congrArg Matrix.det isom
  rw [det_mul,det_mul,det_transpose,← RingHom.map_det] at e
  apply mul_right_cancel₀ nd
  rw [one_mul,mul_right_comm]
  exact e

theorem Deep.determinant (deep : g ∈ P t I (2*q+1))
    (ha : ∀ σ : F →+* ℝ, σ a < 0)
    {M H : Mat K} (nd : H.det ≠ 0)
    (isom : Mᵀ * H * (starRingEnd K).mapMatrix M = H)
    (int : IsIntegral ℤ M.det)
    (i : I) (σ : K →+* ℚ_[t]) (at_t : (g.2 i).val.det = σ M.det) :
    M.det = 1 := by
  obtain ⟨n,pos,e⟩ := root_of_unit ha int (determinant_norm nd isom)
  have eq : (g.2 i).val.det^n = 1 := by rw [at_t,← map_pow,e,map_one]
  apply σ.injective
  rw [← at_t,principal_det deep i pos eq,map_one]

end
end ACSP.Picard.Sim
