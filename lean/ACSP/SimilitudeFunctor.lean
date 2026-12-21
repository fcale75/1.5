import ACSP.SimilitudeOverAlgebra

/-! # Unitary similitudes with a single scalar over a commutative ring -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "B" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
variable (S : Type) [CommRing S] [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S]
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "L" => GL (Fin 3) S
local notation "U" => GL (Fin 3) (R)
variable (d : Fin 3 → Fˣ)

section Ring
variable {A : Type} [CommRing A] (H : Matrix (Fin 3) (Fin 3) A)
    (j : A →+* A) (u : S →+* A)

def preservingGroup : Subgroup (Sˣ × GL (Fin 3) A) where
  carrier := {x | x.2.valᵀ * H * j.mapMatrix x.2.val = u x.1.val • H}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq,Prod.snd_mul,Units.val_mul,transpose_mul,Prod.fst_mul,map_mul] at *
    rw [mul_assoc _ _ H,← mul_assoc _ _ (j.mapMatrix y.2.val),
      mul_assoc y.2.valᵀ,hx,Matrix.mul_smul,Matrix.smul_mul,hy,mul_smul]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq,Prod.snd_inv,Prod.fst_inv] at *
    apply (Units.map u.toMonoidHom x.1).isUnit.smul_left_cancel.mp
    change u x.1.val • _ = u x.1.val • u (x.1⁻¹).val • H
    rw [← mul_smul,← map_mul,Units.mul_inv,map_one,one_smul,
      ← Matrix.smul_mul,← Matrix.mul_smul,← hx,← mul_assoc,← mul_assoc,← transpose_mul,
      Units.mul_inv,transpose_one,one_mul,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

end Ring

def groupOver (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) :=
  preservingGroup S (matrixOver a d S) (starOver a S).toRingHom
    (algebraMap S (S ⊗[ℚ] (QuadraticAlgebra F a 0)))

theorem groupOver_iff (m : Sˣ) (X : U) :
    (m,X) ∈ groupOver S a d ↔ algebraEquation S d m X := Iff.rfl

def forgetConjugates (count : C) (s : (I) → (T)) :
    groupOver S a d →* Sˣ × ((I) → (L)) where
  toFun x := (x.val.1,fun i => blocks S count x.val.2 (s i))
  map_one' := by simp; rfl
  map_mul' x y := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact congrFun (map_mul (blocks S count) x.val.2 y.val.2) (s i)

theorem forget_injective (count : C) (s : (I) → (T)) (hs : Section s) :
    Function.Injective (forgetConjugates S d count s) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have m : x.val.1 = 1 := congrArg Prod.fst hx
  have h (i : I) : blocks S count x.val.2 (s i) = 1 := congrFun (congrArg Prod.snd hx) i
  refine Subtype.ext (Prod.ext m ((blocks S count).injective ?_))
  change blocks S count x.val.2 = blocks S count 1
  rw [map_one]
  funext τ
  rcases pair (hs (below τ)).symm with e | e
  · exact (congrArg (blocks S count x.val.2) e).trans (h _)
  have r := (block_equations S d count x.val.1 x.val.2).mp x.property (s (below τ))
  rw [h,m,Units.val_one,transpose_one,one_mul,Units.val_one,one_smul] at r
  apply Units.ext
  change (blocks S count x.val.2 τ).val = 1
  rw [e]
  exact (gramOver S d _).isUnit.mul_left_cancel (r.trans (mul_one _).symm)

end
end ACSP.Picard.Sim.Geometric
