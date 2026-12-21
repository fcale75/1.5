import ACSP.ThetaLattice
import ACSP.WeilParameter
import ACSP.WeilCore
import ACSP.Levi

/-!
# The central involution from covariance

The operator for minus one followed by reflection commutes with
the Schrödinger operators. It is scalar. Squaring shows that this
scalar is one in characteristic two.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

section
omit [TopologicalSpace P] [IsTopologicalRing P]

def negation : GroupSp I P := levi (-1 : GL I P)

theorem negation_val : (negation : GroupSp I P).val = -1 := by
  change fromBlocks (-1 : Matrix I I P) 0 0 (-1 : Matrix I I P)ᵀ = -1
  rw [transpose_neg,transpose_one]
  conv_rhs => rw [← fromBlocks_one (l := I) (m := I),Matrix.fromBlocks_neg]
  simp

theorem negation_central (g : GroupSp I P) : g * negation = negation * g := by
  apply Subtype.ext
  change g.val * negation.val = negation.val * g.val
  rw [negation_val,Matrix.mul_neg,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_one]

theorem negation_act (m : Vec I P) : act negation m = -m := by
  rw [act,negation_val,neg_mulVec,one_mulVec]

theorem negation_sq : (negation : GroupSp I P) * negation = 1 := by
  apply Subtype.ext
  change (negation : GroupSp I P).val * negation.val = 1
  rw [negation_val,neg_mul_neg,Matrix.one_mul]

end

def reflect : Test k I P →ₗ[k] Test k I P :=
  Schwartz.weighted (Homeomorph.neg _) (fun _ => 1) (IsLocallyConstant.const 1)

omit [Fintype I] [DecidableEq I] in
theorem reflect_val (f : Test k I P) (x : I → P) : (reflect f).val x = f.val (-x) := by
  change ((1 : kˣ) : k) * f.val (-x) = f.val (-x)
  rw [Units.val_one,one_mul]

omit [DecidableEq I] in
theorem reflect_op (m : Vec I P) (t : P) (f : Test k I P) :
    reflect (S lc (-m) t f) = S lc m t (reflect f) := by
  obtain ⟨u,y,rfl⟩ := Sp.split m
  have neg : -(Sum.elim u y) = Sum.elim (-u) (-y) := by ext (j|j) <;> rfl
  apply Subtype.ext
  funext x
  rw [reflect_val,neg,apply_pair,apply_pair,reflect_val,smul_neg,
    show -x - -((2:P)⁻¹ • y) = -(x - (2:P)⁻¹ • y) by abel,
    neg_dotProduct,dotProduct_neg,neg_neg,show -x - -y = -(x-y) by abel]

variable [CharP k 2]

theorem Covariant.inversion (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (f : Test k I P) (x : I → P) :
    (ω negation f).val x = f.val (-x) := by
  let T := reflect.comp (ω negation).toLinearMap
  have comm (v : Vec I P) (t : P) (y : Test k I P) : T (S lc v t y) = S lc v t (T y) := by
    change reflect (ω negation (S lc v t y)) = S lc v t (reflect (ω negation y))
    rw [← LinearEquiv.mul_apply,cov,negation_act,LinearEquiv.mul_apply,reflect_op]
  obtain ⟨a,ha⟩ := scalar lc nt T comm φ one
  have val (y : Test k I P) (z : I → P) : (ω negation y).val z = a * y.val (-z) := by
    have h := congrArg (fun v : Test k I P => v.val (-z)) (ha y)
    simpa only [T,LinearMap.comp_apply,LinearEquiv.coe_coe,reflect_val,neg_neg,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] using h
  have aa := val (ω negation φ) 0
  rw [← LinearEquiv.mul_apply,← map_mul,negation_sq,map_one,val,neg_zero,neg_zero] at aa
  change φ.val 0 = a * (a * φ.val 0) at aa
  rw [one,mul_one] at aa
  have eq : a = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a^2 = 1^2 by rw [sq a,one_pow]; exact aa.symm)
      with p|p
    · exact p
    simpa only [CharTwo.neg_eq] using p
  rw [val,eq,one_mul]

end
end ACSP.Sp.Parameter
