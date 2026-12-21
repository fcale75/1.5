import ACSP.ConjugateEmbeddings
import ACSP.ProjectiveProduct

/-! # Similitude equations after splitting the CM field -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)

omit [NumberField F] in
def gramAt (i : I) : L := GeneralLinearGroup.map i.toRingHom (gramMatrix d)

theorem gram_symmetric (i : I) : (gramAt d i).valᵀ = (gramAt d i).val := by
  change ((i.toRingHom).mapMatrix (gramMatrix d).val)ᵀ = _
  apply Matrix.ext
  intro l m
  change i ((gramMatrix d).val m l) = i ((gramMatrix d).val l m)
  rw [show (gramMatrix d).val = diagonal (fun j => (d j).val) from rfl,diagonal_apply,diagonal_apply]
  by_cases e : l = m
  · subst m
    rfl
  simp [e,Ne.symm e]

def eqn (x : Kˣ × ((T) → (L))) : Prop :=
  ∀ τ, (x.2 τ).valᵀ * (gramAt d (below τ)).val * (x.2 (bar τ)).val =
    x.1.val • (gramAt d (below τ)).val

def points (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) (K : Type)
    [Field K] [CharZero K] : Subgroup (Kˣ × ((QuadraticAlgebra F a 0 →ₐ[ℚ] K) → GL (Fin 3) K)) where
  carrier := {x | eqn d x}
  one_mem' := by intro τ; simp
  mul_mem' := by
    intro x y hx hy τ
    simp only [Prod.snd_mul,Pi.mul_apply,Units.val_mul,transpose_mul,Prod.fst_mul]
    rw [mul_assoc _ _ (gramAt d (below τ)).val,← mul_assoc _ _ (y.2 (bar τ)).val,
      mul_assoc (y.2 τ).valᵀ,hx τ,Matrix.mul_smul,Matrix.smul_mul,hy τ,mul_smul]
  inv_mem' := by
    intro x hx τ
    have e := hx τ
    simp only [Prod.snd_inv,Pi.inv_apply,Prod.fst_inv,Units.val_inv_eq_inv_val]
    rw [eq_inv_smul_iff₀ x.1.ne_zero,← Matrix.smul_mul,← Matrix.mul_smul,← e]
    rw [← mul_assoc,← mul_assoc,← transpose_mul,Units.mul_inv,transpose_one,
      one_mul,mul_assoc,Units.mul_inv,mul_one]

/-- One matrix from each conjugate pair and the common multiplier. -/
def coordinates (s : (I) → (T)) : points a d K →* Kˣ × ((I) → (L)) where
  toFun x := (x.val.1,fun i => x.val.2 (s i))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordinates_injective (s : (I) → (T)) (hs : Section s) :
    Function.Injective (coordinates d s) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have m : x.val.1 = 1 := congrArg Prod.fst hx
  have h (i : I) : x.val.2 (s i) = 1 := congrFun (congrArg Prod.snd hx) i
  refine Subtype.ext (Prod.ext m (funext fun τ => ?_))
  rcases pair (hs (below τ)).symm with e | e
  · exact (congrArg x.val.2 e).trans (h _)
  have r := x.property (s (below τ))
  rw [h,m,Units.val_one,transpose_one,one_mul,Units.val_one,one_smul] at r
  apply Units.ext
  change (x.val.2 τ).val = 1
  rw [e]
  exact (gramAt d _).isUnit.mul_left_cancel (r.trans (mul_one _).symm)

end
end ACSP.Picard.Sim.Geometric
