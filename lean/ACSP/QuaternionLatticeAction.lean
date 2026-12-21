import ACSP.QuaternionActionModel

/-! # The stabilizer of an arbitrary full integral lattice

Choose a rational basis b and take the inverse image of the integer
vectors. The stabilizer acts on those integer vectors. In particular the
matrix reduced modulo n is defined without an orthogonal basis. -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Principal
noncomputable section
variable {D W T : Type} [DivisionRing D] [StarRing D] [AddCommGroup W] [Module D W]
    (H : Form D W) (b : W ≃+ (T → ℚ))

def inBasis := actionInBasis (definingAction H) b

theorem inBasis_mul (g h : H.group) (x : T → ℚ) :
    inBasis H b (g*h) x = inBasis H b g (inBasis H b h x) := by
  change b (g.val (h.val (b.symm x))) = b (g.val (b.symm (b (h.val (b.symm x)))))
  rw [b.symm_apply_apply]

theorem inBasis_one (x : T → ℚ) : inBasis H b 1 x = x := b.apply_symm_apply x

def preservesBasisLattice (g : H.group) : Prop :=
  ∀ x : T → ℤ, ∃ y : T → ℤ, inBasis H b g (rationalValues x) = rationalValues y

theorem preserves_mul {g h : H.group} (u : preservesBasisLattice H b g)
    (v : preservesBasisLattice H b h) : preservesBasisLattice H b (g*h) := by
  intro x
  obtain ⟨y,e⟩ := v x
  rw [inBasis_mul,e]
  exact u y

def latticeStabilizer : Subgroup H.group where
  carrier := {g | preservesBasisLattice H b g ∧ preservesBasisLattice H b g⁻¹}
  one_mem' := by
    have h : preservesBasisLattice H b 1 := fun x => ⟨x,inBasis_one H b _⟩
    exact ⟨h,by rw [inv_one]; exact h⟩
  inv_mem' := fun {g} h => ⟨h.2,by rw [inv_inv]; exact h.1⟩
  mul_mem' := fun {g h} a c => ⟨preserves_mul H b a.1 c.1,
    by rw [mul_inv_rev]; exact preserves_mul H b c.2 a.2⟩

local notation "Γ" => latticeStabilizer H b

theorem integer_injective : Function.Injective (rationalValues (I := T)) := by
  intro x y h
  exact funext fun i => Int.cast_injective (congrFun h i : (x i : ℚ) = y i)

theorem integer_add (x y : T → ℤ) :
    rationalValues (x + y) = rationalValues x + rationalValues y := by
  funext i
  simp [rationalValues]

def integerMap (g : Γ) (x : T → ℤ) : T → ℤ := (g.property.1 x).choose

theorem integerMap_apply (g : Γ) (x : T → ℤ) :
    rationalValues (integerMap H b g x) = inBasis H b g.val (rationalValues x) :=
  (g.property.1 x).choose_spec.symm

def latticeOperator (g : Γ) : Module.End ℤ (T → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := integerMap H b g
    map_zero' := by
      apply integer_injective
      rw [integerMap_apply,show rationalValues (0 : T → ℤ) = 0 by funext i; simp [rationalValues],
        map_zero]
    map_add' := by
      intro x y
      apply integer_injective
      rw [integerMap_apply,integer_add,integer_add,map_add,integerMap_apply,integerMap_apply] }

def latticeRepresentation : (Γ) →* Module.End ℤ (T → ℤ) where
  toFun := latticeOperator H b
  map_one' := by
    apply LinearMap.ext
    intro x
    change integerMap H b 1 x = x
    apply integer_injective
    rw [integerMap_apply,Subgroup.coe_one,inBasis_one]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    change integerMap H b (g*h) x = integerMap H b g (integerMap H b h x)
    apply integer_injective
    rw [integerMap_apply,integerMap_apply,integerMap_apply,Subgroup.coe_mul,inBasis_mul]

end
end ACSP.Arithmetic.IntegralRows
