import ACSP.IndependentPairs
import ACSP.AxisDilation

/-!
# The three-variable model in coordinates adapted to the last axis

Write a column as (z₁,z₂,t). The input is the action of Sp₆ on
the space of locally constant compactly supported functions with
the formulas for the upper shears and the Siegel Levi.
-/
namespace ACSP.Sp
open Matrix Hermitian.QuaternionModel Shear Slices Weil Axis
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [Field k]

def column (P : Type*) [Field P] : (P × P × P) ≃ₗ[P] Col P where
  toFun x := ![x.2.1,x.2.2,x.1]
  invFun x := (x 2,x 0,x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> rfl

variable [TopologicalSpace P]

def columnHomeo (P : Type*) [Field P] [TopologicalSpace P] : P × P × P ≃ₜ Col P where
  toEquiv := (column P).toEquiv
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd.fst
    · exact continuous_snd.snd
    · exact continuous_fst
  continuous_invFun := (continuous_apply 2).prodMk
    ((continuous_apply 0).prodMk (continuous_apply 1))

abbrev Three (k P : Type*) [Field k] [TopologicalSpace P] := Schwartz k (P × P × P)

structure ThreeVariables (ψ : P → kˣ) (c : P) where
  ω : GroupSp (Fin 3) P →* Three k P ≃ₗ[k] Three k P
  shear : ∀ B : Mat P, ∀ h : B.IsSymm, ∀ y x,
    (ω (upper B h) y).val x = (ψ (trace (point c (column P x) * B)) : k) * y.val x
  change : ∀ A : GL (Fin 3) P, ∀ y x,
    (ω (levi A) y).val x = y.val ((column P).symm (A.valᵀ *ᵥ column P x))

namespace ThreeVariables
variable {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    {a : SpecialLinearGroup (Fin 2) P →* GroupSp (Fin 3) P}

def scalar : ScalarModel ψ c M.ω where
  val := Schwartz.evaluate (columnHomeo P).symm
  inj := Schwartz.injective _
  lc f := f.property.1.comp_continuous (columnHomeo P).symm.continuous
  onto := Schwartz.onto _
  shear B h y u := by
    change (M.ω _ y).val ((column P).symm u) = _ * y.val ((column P).symm u)
    rw [M.shear,LinearEquiv.apply_symm_apply]
  changeVars A y u := by
    change (M.ω _ y).val ((column P).symm u) = y.val ((column P).symm _)
    rw [M.change,LinearEquiv.apply_symm_apply]

theorem eval (f : Three k P) (x : P × P × P) : M.scalar.val f (column P x) = f.val x := rfl

theorem compact (f : Three k P) : IsCompact (Function.support (M.scalar.val f)) :=
  (columnHomeo P).symm.isCompact_preimage.mpr f.property.2

theorem dilation (r : Pˣ) (f : Three k P) (t : P) (z : P × P) :
    (M.ω (dilateOthers r) f).val (t,z) = f.val (t,r.val • z) := by
  rw [dilateOthers,M.change]
  apply congrArg f.val
  apply (column P).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  fin_cases i <;> simp [gramMatrix,mulVec_diagonal] <;> rfl

theorem scales (h : ActsOnPair 2 a) : Scales (M.ω.comp a) := by
  intro r nr f
  let b := Units.mk0 r nr
  refine ⟨M.ω (dilateOthers b) f,M.dilation b f,?_⟩
  intro g t z
  rw [MonoidHom.comp_apply,← LinearEquiv.mul_apply,
    ((h.dilate g b).map M.ω).eq,LinearEquiv.mul_apply]
  exact M.dilation b _ _ _

theorem reflect (f : Three k P) (t : P) (z : P × P) :
    (M.ω (levi (-1 : GL (Fin 3) P) * dilateOthers (-1)) f).val (t,z) = f.val (-t,z) := by
  rw [map_mul,LinearEquiv.mul_apply,M.change]
  have e : (column P).symm ((-1 : Mat P)ᵀ *ᵥ column P (t,z)) = (-t,-z) := by
    rw [transpose_neg,transpose_one,neg_mulVec,one_mulVec, map_neg,LinearEquiv.symm_apply_apply]
    rfl
  change (M.ω (dilateOthers (-1)) f).val ((column P).symm ((-1 : Mat P)ᵀ *ᵥ _)) = _
  rw [e,dilation]
  simp

theorem even (h : ActsOnPair 2 a) (g : SpecialLinearGroup (Fin 2) P) (f : Three k P)
    (ev : ∀ t z, f.val (-t,z) = f.val (t,z)) (t : P) (z : P × P) :
    (M.ω (a g) f).val (-t,z) = (M.ω (a g) f).val (t,z) := by
  let u : GroupSp (Fin 3) P := levi (-1 : GL (Fin 3) P) * dilateOthers (-1)
  have comm : Commute (a g) u :=
    Commute.mul_right (show Commute _ _ from levi_neg (a g)) (h.dilate g (-1))
  have eq : M.ω u f = f := by
    apply Subtype.ext
    funext x
    exact (M.reflect f x.1 x.2).trans (ev _ _)
  rw [← M.reflect,← LinearEquiv.mul_apply,← (comm.map M.ω).eq,LinearEquiv.mul_apply,eq]

end ThreeVariables
end
end ACSP.Sp
