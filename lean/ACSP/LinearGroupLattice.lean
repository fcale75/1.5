import ACSP.QuaternionLatticeKernel

/-! # The kernel of reduction for a linear group in any rational basis -/
namespace ACSP.Arithmetic.Principal.LinearGroup
open Kernel IntegralRows
noncomputable section
variable {F W T : Type} [Field F] [AddCommGroup W] [Module F W]
    (H : Subgroup (W ≃ₗ[F] W)) (b : W ≃+ (T → ℚ))

def action (g : H) : W ≃+ W := g.val.toAddEquiv

def inBasis := actionInBasis (action H) b

theorem inBasis_mul (g h : H) (x : T → ℚ) :
    inBasis H b (g*h) x = inBasis H b g (inBasis H b h x) := by
  change b (g.val (h.val (b.symm x))) = b (g.val (b.symm (b (h.val (b.symm x)))))
  rw [b.symm_apply_apply]

theorem inBasis_one (x : T → ℚ) : inBasis H b 1 x = x := b.apply_symm_apply x

def preservesBasisLattice (g : H) : Prop :=
  ∀ x : T → ℤ, ∃ y : T → ℤ, inBasis H b g (rationalValues x) = rationalValues y

theorem preserves_mul {g h : H} (u : preservesBasisLattice H b g)
    (v : preservesBasisLattice H b h) : preservesBasisLattice H b (g*h) := by
  intro x
  obtain ⟨y,e⟩ := v x
  rw [inBasis_mul,e]
  exact u y

def latticeStabilizer : Subgroup H where
  carrier := {g | preservesBasisLattice H b g ∧ preservesBasisLattice H b g⁻¹}
  one_mem' := by
    have h : preservesBasisLattice H b 1 := fun x => ⟨x,inBasis_one H b _⟩
    exact ⟨h,by rw [inv_one]; exact h⟩
  inv_mem' := fun {g} h => ⟨h.2,by rw [inv_inv]; exact h.1⟩
  mul_mem' := fun {g h} a c => ⟨preserves_mul H b a.1 c.1,
    by rw [mul_inv_rev]; exact preserves_mul H b c.2 a.2⟩

local notation "Γ" => latticeStabilizer H b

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


variable [Fintype T] [DecidableEq T]

theorem integral_columns (g : H)
    (h : ∀ i j : T, ∃ z : ℤ, inBasis H b g (Pi.single j 1) i = z) :
    preservesBasisLattice H b g := by
  choose z hz using h
  intro x
  refine ⟨fun i => ∑ j, x j * z i j,?_⟩
  funext i
  rw [rational_expansion]
  simp only [rationalValues,hz,Int.cast_sum,Int.cast_mul]

local notation "A" => latticeRepresentation H b

def basisModel : IntegralModel (Γ).subtype A where
  injective := (Γ).subtype_injective
  coords := actionEntries (action H) b
  agree := by
    intro g
    funext ⟨u,i,j⟩
    have eq (a : Γ) : inBasis H b a.val (Pi.single j 1) i =
        (((A) a (Pi.single j 1) i : ℤ) : ℚ) := by
      have h := integerMap_apply H b a (Pi.single j 1)
      rw [show rationalValues (Pi.single j 1) = Pi.single j 1 by
        funext t; simp [rationalValues,Pi.single_apply,apply_ite]] at h
      exact congrFun h.symm i
    cases u
    · exact eq g
    exact eq g⁻¹
  integral := by
    intro g h
    exact ⟨⟨g,integral_columns H b g (fun i j => h (false,i,j)),
      integral_columns H b g⁻¹ (fun i j => h (true,i,j))⟩,rfl⟩

theorem basisModel_defining : modelsAction (action H) (basisModel H b) :=
  modelsAction.of_entries b rfl

theorem lattice_order_two (h : ActionOrderTwo (action H)) :
    Nonempty (Kernel.Ab (Principal.projection A).ker ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab (Principal.projection A).ker) :=
  h (basisModel H b) (basisModel_defining H b)

end
end ACSP.Arithmetic.Principal.LinearGroup
