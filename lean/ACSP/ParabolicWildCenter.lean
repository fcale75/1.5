import ACSP.ParabolicCenterAction
import ACSP.InverseWeilParameter
import ACSP.WildTraceCenter

/-! # Recover the wild comparison by restriction of the centre

Precompose evaluation by the contragredient to use arithmetic reciprocity.
The action on smooth representations is unchanged. The comparison below
works on any nonzero embedded representation, without simplicity. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil
open scoped Matrix
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "G" => GroupAt ℚ_[t] I
local notation "W" => weil t

attribute [local instance] ParabolicCenter.ringZ ParabolicCenter.ringT
variable [Fintype I] (P : ParabolicCenter t I k)

def ParabolicCenter.arithmetic (φ : (W) →* GroupAt k I) : P.Z →+* k :=
  P.eval (dualGroup.comp φ)

theorem ParabolicCenter.embedded {X : Type} [AddCommGroup X] [Module k X]
    (σ : (G) →* X ≃ₗ[k] X) (sm : Smooth σ)
    (q : kˣ) (hq : q.val = (t:k)) (η : (T) →* kˣ) (lc : IsLocallyConstant η)
    (e : Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I q * η) σ) (z : P.Z) (x : X) :
    P.center.act σ sm z x = P.arithmetic (toralImage η) z • x := by
  obtain ⟨f,inj,act⟩ := e
  let χ := halfModulus t I q * η
  have smoothχ : IsLocallyConstant χ :=
    (torusTwist_smooth (t := t) 1 (inverseHalf (I := I) q)).inv.mul lc
  have norm : normalized 1 (inverseHalf q) χ = η := mul_left_cancel (normalize_cancel q χ)
  apply inj
  rw [P.center.natural σ (Principal.series (upper ℚ_[t] I) diag χ) sm
    (Principal.smooth _ _ _) f act,P.induced_scalar χ smoothχ q hq,norm,
    map_smul,ParabolicCenter.arithmetic,dual_toral]

def ParabolicCenter.wild : WildTraceCenter t I k where
  Z := P.Z
  center := P.center
  eval := P.arithmetic
  invariant := by
    intro φ B
    unfold ParabolicCenter.arithmetic
    congr 1
    apply P.invariant
    refine ⟨dualGroup ((1,B) : GroupAt k I)⁻¹,fun w => ?_⟩
    change dualGroup (((1,B) : GroupAt k I)⁻¹ * φ w * ((1,B) : GroupAt k I)⁻¹⁻¹) = _
    rw [map_mul,map_mul,map_inv dualGroup ((1,B) : GroupAt k I)⁻¹]
    rfl
  attach := by
    intro X _ _ _ σ sm _ _ q hq η lc _ e
    let φ := toralImage η
    refine ⟨φ,(torusParameter_smooth lc).comp diag,?_,?_⟩
    · intro i w _
      change (diagGL ((torusParameter η w).2 i)).val.trace = _
      rw [diagGL_val,Matrix.trace_diagonal]
    let _ : Module P.Z X := Module.compHom X (P.center.act σ sm)
    obtain ⟨v,hv⟩ := exists_ne (0 : X)
    refine ⟨LocalizedModule.mk v (1 : denominators (P.arithmetic φ)),
      LocalizedModule.mk (0 : X) 1,fun eq => ?_⟩
    obtain ⟨z,hz⟩ := LocalizedModule.mk_eq.mp eq
    rw [one_smul,one_smul,smul_zero] at hz
    change P.center.act σ sm z.val v = 0 at hz
    rw [P.embedded σ sm q hq η lc e] at hz
    exact smul_ne_zero (show P.arithmetic φ z.val ≠ 0 from z.property) hv hz

end
end ACSP.Picard.Sim
