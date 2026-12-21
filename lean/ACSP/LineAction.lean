import ACSP.ComplexSimilitudes
import ACSP.QuotientVanishing

/-!
# The action on the Siegel domain

Normalize the image of a negative line by dividing by its first
coordinate. Multiplicativity follows from uniqueness of the
normalized representative.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open ACSP.QuasiSplit ACSP.Picard.Sim
variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))
local notation "Γ" => GU (witt (1 : E))
local notation "H" => witt (1 : ℂ)

def normalize (x : V) (h : form x < 0) : Line :=
  ⟨(x 0)⁻¹ • x,by
    refine ⟨inv_mul_cancel₀ (first_ne h),?_⟩
    rw [form_smul]
    exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (inv_ne_zero (first_ne h))) h⟩

theorem normalize_spec (x : V) (h : form x < 0) :
    x 0 • (normalize x h).val = x := smul_inv_smul₀ (first_ne h) x

theorem normalize_unique (x : V) (h : form x < 0) (y : Line) (a : ℂ)
    (e : a • y.val = x) : normalize x h = y := by
  have eq : x 0 = a := by rw [← e,Pi.smul_apply,y.property.1,smul_eq_mul,mul_one]
  apply Subtype.ext
  change (x 0)⁻¹ • x = y.val
  have ha : a ≠ 0 := eq ▸ first_ne h
  rw [eq,← e,inv_smul_smul₀ ha]

include st in
theorem move_neg (g : Γ) (x : Line) : form (mat φ g *ᵥ x.val) < 0 := by
  rw [form_move φ st]
  exact mul_neg_of_pos_of_neg (positive_multiplier φ st g) x.property.2

def act (g : Γ) (x : Line) : Line :=
  normalize _ (move_neg φ st g x)

theorem act_spec (g : Γ) (x : Line) :
    (mat φ g *ᵥ x.val) 0 • (act φ st g x).val = mat φ g *ᵥ x.val :=
  normalize_spec _ _

abbrev action : MulAction Γ Line where
  smul := act φ st
  one_smul x := by
    apply normalize_unique _ (move_neg φ st 1 x) _ 1
    simp [mat]
  mul_smul g h x := by
    change act φ st (g*h) x = act φ st g (act φ st h x)
    let y := act φ st h x
    let a := (mat φ h *ᵥ x.val) 0
    let b := (mat φ g *ᵥ y.val) 0
    apply normalize_unique _ _ _ (a * b)
    have eq : mat φ (g*h) = mat φ g * mat φ h := by
      unfold mat
      rw [Subgroup.coe_mul,Prod.snd_mul,Units.val_mul,map_mul]
    rw [eq,← mulVec_mulVec,mul_smul,act_spec,← mulVec_smul]
    rw [show a • y.val = _ from act_spec φ st h x]

theorem continuous_act (g : Γ) : Continuous (act φ st g) := by
  have c : Continuous (fun x : Line => mat φ g *ᵥ x.val) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Line => ∑ j, mat φ g i j * x.val j)
    apply continuous_finsetSum
    intro j _
    have ev : Continuous (fun z : V => z j) := continuous_apply j
    exact continuous_const.mul (ev.comp continuous_subtype_val)
  apply Continuous.subtype_mk
  exact ((continuous_apply 0 |>.comp c).inv₀ (fun x => first_ne (move_neg φ st g x))).smul c

def symmetricSpace : Domain Γ := by
  let _ := action φ st
  let _ : ContinuousConstSMul Γ Line := ⟨continuous_act φ st⟩
  exact { D := Line }

end
end ACSP.Picard.NegativeLines
