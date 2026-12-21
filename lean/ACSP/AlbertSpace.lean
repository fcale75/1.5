import ACSP.HermitianSkew

/-!
# The Albert space and its automorphisms

The definition uses the matrix square, which agrees with the
Jordan square. Polarization recovers the Jordan product.
-/
namespace ACSP.Cayley.Double
open Matrix
noncomputable section
variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]

def ScalarStar (F O : Type) [Field F] [NonAssocRing O] [Module F O] [StarRing O] : Prop :=
  ∀ (a : F) (x : O), star (a • x) = a • star x

variable (h : Fin 3 → Fˣ) (S : ScalarStar F O)

def space (h : Fin 3 → Fˣ) (S : ScalarStar F O) : Submodule F (Mat O) where
  carrier := {p | SelfAdjoint h p}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro x y hx hy i j
    rw [Matrix.add_apply,Matrix.add_apply,star_add,smul_add,smul_add,hx i j,hy i j]
  smul_mem' := by
    intro a x hx i j
    rw [Matrix.smul_apply,Matrix.smul_apply,S,smul_comm (h i : F),hx i j,
      smul_comm (h j : F)]

variable [IsScalarTower F O O] [SMulCommClass F O O] {h S}

theorem square_mem {p : Mat O} (hp : SelfAdjoint h p) : SelfAdjoint h (p * p) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,star_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [star_mul,← smul_mul_assoc,hp i k,smul_mul_assoc,← mul_smul_comm,hp k j,
    mul_smul_comm]

def sq (x : space h S) : space h S := ⟨x.val * x.val,square_mem x.property⟩

def jordan (x y : space h S) : space h S :=
  (2 : F)⁻¹ • (sq (x+y) - sq x - sq y)

theorem jordan_apply (x y : space h S) :
    (jordan x y).val = (2 : F)⁻¹ • (x.val * y.val + y.val * x.val) := by
  change (2 : F)⁻¹ • ((x.val + y.val) * (x.val + y.val) - x.val * x.val - y.val * y.val) = _
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  congr 1
  abel

def automorphisms (h : Fin 3 → Fˣ) (S : ScalarStar F O) :
    Subgroup (space h S ≃ₗ[F] space h S) where
  carrier := {g | ∀ x, g (sq x) = sq (g x)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,hb x,ha]
  inv_mem' := by
    intro g hg x
    change g.symm (sq x) = sq (g.symm x)
    apply g.injective
    rw [g.apply_symm_apply,hg,g.apply_symm_apply]

theorem preserve (g : automorphisms h S) (x y : space h S) :
    g.val (jordan x y) = jordan (g.val x) (g.val y) := by
  rw [jordan,jordan,map_smul,map_sub,map_sub,g.property,g.property,g.property,map_add]

end
end ACSP.Cayley.Double
