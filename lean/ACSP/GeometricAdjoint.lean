import ACSP.GeometricCoordinates

/-! # The quotient by the center at a completely split field -/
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
local notation "G" => (points a d K : Type)
local notation "Q" => (G) ⧸ Subgroup.center (G)
local notation "π" => QuotientGroup.mk' (Subgroup.center (G))

def project (s : (I) → (T)) : (G) →* ((I) → (P)) where
  toFun x i := ProjGenLinGroup.mk (x.val.2 (s i))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_surjective (s : (I) → (T)) (hs : Section s) :
    Function.Surjective (project d s) := by
  intro x
  choose g hg using fun i => ProjGenLinGroup.mk_surjective (x i)
  obtain ⟨y,hy⟩ := coordinates_surjective d s hs (1,g)
  refine ⟨y,funext fun i => ?_⟩
  have eq : y.val.2 (s i) = g i := congrFun (congrArg Prod.snd hy) i
  change ProjGenLinGroup.mk (y.val.2 (s i)) = x i
  rw [eq,hg]

theorem center_iff (s : (I) → (T)) (hs : Section s) (x : G) :
    x ∈ Subgroup.center (G) ↔ ∀ i, x.val.2 (s i) ∈ Subgroup.center (L) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h i
    apply Subgroup.mem_center_iff.mpr
    intro A
    obtain ⟨y,hy⟩ := coordinates_surjective d s hs (1,fun _ => A)
    have eq : y.val.2 (s i) = A := congrFun (congrArg Prod.snd hy) i
    rw [← eq]
    exact congrArg (fun z : G => z.val.2 (s i)) (h y)
  intro h y
  apply coordinates_injective d s hs
  refine Prod.ext (mul_comm y.val.1 x.val.1) (funext fun i => ?_)
  exact Subgroup.mem_center_iff.mp (h i) (y.val.2 (s i))

theorem project_kernel (s : (I) → (T)) (hs : Section s) :
    Subgroup.center (G) = (project d s).ker := by
  apply SetLike.ext
  intro x
  rw [center_iff d s hs,MonoidHom.mem_ker,funext_iff]
  exact forall_congr' (fun i => ProjGenLinGroup.mk_eq_one.symm)

def factors (s : (I) → (T)) (hs : Section s) : (Q) ≃* ((I) → (P)) :=
  let e := project_kernel d s hs
  MulEquiv.ofBijective (QuotientGroup.lift _ (project d s) e.le)
    ⟨(QuotientGroup.injective_lift_iff _ _ _).mpr e,fun x => by
      obtain ⟨y,hy⟩ := project_surjective d s hs x
      exact ⟨π y,hy⟩⟩

theorem factors_value (s : (I) → (T)) (hs : Section s) (x : G) (i : I) :
    factors d s hs (π x) i = ProjGenLinGroup.mk (x.val.2 (s i)) := rfl

end
end ACSP.Picard.Sim.Geometric
