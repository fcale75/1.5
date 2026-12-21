import ACSP.PrimeSquareClasses
import ACSP.PrimeTopology

/-! # A common positive value satisfying local conditions away from one place -/
namespace ACSP.QuadraticForms
open Filter NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing Classical
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ι" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

def Positive (a : F) : Prop := ∀ σ : F →+* ℝ, 0 < σ a

def UnitAt (v : Pl) (x : K v) : Prop :=
  x ∈ v.adicCompletionIntegers F ∧ x⁻¹ ∈ v.adicCompletionIntegers F ∧ x ≠ 0

theorem unitAt_val (v : Pl) (a : Fˣ) (e : val v ((data F).δ a) = 1) :
    UnitAt v ((ι v) a.val) := by
  have h : Valued.v ((ι v) a.val) = 1 := by
    rw [← WithZero.coe_one]
    exact (coe_val v ((data F).δ a)).symm.trans (congrArg _ e)
  exact ⟨(HeightOneSpectrum.mem_adicCompletionIntegers _ F v).mpr h.le,
    (HeightOneSpectrum.mem_adicCompletionIntegers _ F v).mpr (by rw [map_inv₀,h,inv_one]),
    (map_ne_zero _).mpr a.ne_zero⟩

theorem patch (pr : PrimeApproximation F)
    (P : ∀ v : Pl, K v → Prop) (Q : Pl → Prop)
    (scale : ∀ v x r, P v x → P v (x*r^2))
    (usual : ∀ᶠ v : Pl in cofinite, Q v ∧ ∀ x, UnitAt v x → P v x)
    (loc : ∀ v : Pl, ∃ x, x ≠ 0 ∧ P v x) :
    ∃ (q : Pl) (_ : Q q) (d : F), d ≠ 0 ∧ Positive d ∧ ∀ v, v ≠ q → P v ((ι v) d) := by
  let S := {v : Pl | ¬(Q v ∧ ∀ x, UnitAt v x → P v x)}
  have fin : S.Finite := mem_cofinite.mp usual
  choose x n h using loc
  let y (v : Pl) := Units.mk0 (x v) (n v)
  obtain ⟨q,hq,d,pos,sq,_,out⟩ := pr fin.toFinset y
  have ok (v : Pl) (hv : v ∉ fin.toFinset) : Q v ∧ ∀ x, UnitAt v x → P v x :=
    of_not_not fun bad => hv (fin.mem_toFinset.mpr bad)
  refine ⟨q,(ok q hq).1,d.val,d.ne_zero,pos,fun v ne => ?_⟩
  by_cases hv : v ∈ fin.toFinset
  · obtain ⟨r,hr⟩ := sq v hv
    have m := (mul_inv_eq_iff_eq_mul.mp hr)
    rw [mul_comm _ (y v),← pow_two] at m
    have eq : (ι v) d.val = x v * r.val^2 := by
      have e := congrArg Units.val m
      rw [Units.val_mul,Units.val_pow_eq_pow_val] at e
      exact e
    rw [eq]
    exact scale _ _ _ (h v)
  exact (ok v hv).2 _ (unitAt_val v d (out v hv ne))

end
end ACSP.QuadraticForms

