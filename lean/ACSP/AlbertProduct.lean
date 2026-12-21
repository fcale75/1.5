import ACSP.AlbertLift
import ACSP.CayleyPlanes
import Mathlib.Analysis.Matrix.Normed

/-!
# The matrix and Jordan products at the auxiliary place

Use the entrywise norm. Both bilinear maps are continuous by finite
dimensionality. No multiplicative norm on the octonions is required.
-/
namespace ACSP.Cayley.Double
open Matrix Topology LocalPower
open scoped Matrix.Norms.Elementwise
noncomputable section

/-- The additive norm and multiplication share the same additive group. -/
class NormedEntries (O : Type) extends NonAssocRing O, NormedAddCommGroup O

variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [FiniteDimensional K O]
    {d : Kˣ} {S : ScalarStar K O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

def continuousBilinear {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] (f : E →ₗ[K] E →ₗ[K] E) : E →L[K] E →L[K] E :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

def matrixProduct (K O : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [NormedEntries O] [NormedSpace K O] [IsScalarTower K O O] [SMulCommClass K O O]
    [FiniteDimensional K O] : Product K (Mat O) where
  one := 1
  mul := continuousBilinear (LinearMap.mk₂ K (fun a b : Mat O => a * b)
    Matrix.add_mul Matrix.smul_mul Matrix.mul_add (fun a x b => Matrix.mul_smul x a b))
  one_mul := Matrix.one_mul
  mul_one := Matrix.mul_one

def unit (d : Kˣ) (S : ScalarStar K O) : space (weights d) S :=
  ⟨1,by
    intro i j
    by_cases e : i = j
    · subst j; simp
    simp [e,Ne.symm e]⟩

variable [CharZero K]

omit [CompleteSpace K] [FiniteDimensional K O] [CharZero K] in
theorem jordan_symm (p q : J) : jordan p q = jordan q p := by
  apply Subtype.ext
  rw [jordan_apply,jordan_apply,add_comm]

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem jordan_unit (p : J) : jordan (unit d S) p = p := by
  apply Subtype.ext
  rw [jordan_apply]
  change (2:K)⁻¹ • (1 * p.val + p.val * 1) = p.val
  rw [Matrix.one_mul,Matrix.mul_one,← two_smul K,inv_smul_smul₀ two_ne_zero]

def jordanLeft (p : J) : J →ₗ[K] J := (2:K)⁻¹ • twiceLeft p

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem left_apply (p q : J) : jordanLeft p q = jordan p q := by
  change (2:K)⁻¹ • (2:K) • jordan p q = jordan p q
  rw [inv_smul_smul₀ two_ne_zero]

def jordanMap (d : Kˣ) (S : ScalarStar K O) :
    space (weights d) S →ₗ[K] space (weights d) S →ₗ[K] space (weights d) S where
  toFun := jordanLeft
  map_add' p q := by
    apply LinearMap.ext
    intro r
    rw [LinearMap.add_apply,left_apply,left_apply,left_apply,jordan_symm (p+q),
      ← left_apply,map_add,left_apply,left_apply,jordan_symm r p,jordan_symm r q]
  map_smul' a p := by
    apply LinearMap.ext
    intro r
    rw [LinearMap.smul_apply,left_apply,left_apply,jordan_symm (a • p),
      ← left_apply,map_smul,left_apply,jordan_symm r p,RingHom.id_apply]

def jordanProduct (d : Kˣ) (S : ScalarStar K O) : Product K (space (weights d) S) where
  one := unit d S
  mul := continuousBilinear (jordanMap d S)
  one_mul p := (left_apply _ _).trans (jordan_unit p)
  mul_one p := (left_apply _ _).trans ((jordan_symm _ _).trans (jordan_unit p))

theorem jordanProduct_apply (p q : J) : (jordanProduct d S).mul p q = jordan p q :=
  left_apply _ _

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem jordan_self (p : J) : jordan p p = sq p := by
  apply Subtype.ext
  rw [jordan_apply,← two_smul K,inv_smul_smul₀ two_ne_zero]
  rfl

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem fixed_unit (g : G) : g.val (unit d S) = unit d S := by
  have h := preserve g (unit d S) (g.val.symm (unit d S))
  rw [jordan_unit,g.val.apply_symm_apply,jordan_symm,jordan_unit] at h
  exact h.symm

end
end ACSP.Cayley.Double
