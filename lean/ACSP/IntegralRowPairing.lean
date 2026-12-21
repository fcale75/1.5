import ACSP.IntegralGram
import ACSP.LocalIsometry

/-! # The integral lattice with the full quaternionic pairing
A lattice containing the coordinate vectors determines every rational isometry.
An additive isometry extends uniquely by testing its pairings with those vectors.
-/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module ShortCover
noncomputable section
variable {F D I L : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [AddCommGroup L]
    (B : QuaternionModel F D) (d : I → Fˣ) (u : L →ₗ[ℤ] (I → D))
local notation "H" => B.hermitian d
local notation "b" => Pi.basisFun D I


def pairing : L →ₗ[ℤ] L →ₗ[ℤ] D :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => AddMonoidHom.toIntLinearMap {
      toFun := fun y => (H).h (u x) (u y)
      map_zero' := by simp [hermitian]
      map_add' := fun y z => by rw [map_add,Form.add_right] }
    map_zero' := by ext y; change (H).h (u 0) (u y) = 0; simp [hermitian]
    map_add' := fun x y => by
      ext z
      change (H).h (u (x+y)) (u z) = (H).h (u x) (u z) + (H).h (u y) (u z)
      rw [map_add,Form.add] }

local notation "S" => isometries (pairing B d u)
variable (axes : ∀ i : I, ∃ z : L, u z = Pi.basisFun D I i)

include axes in
theorem separate (x y : I → D) (h : ∀ z, (H).h x (u z) = (H).h y (u z)) : x = y := by
  ext i
  obtain ⟨z,hz⟩ := axes i
  have a := h z
  rw [hz,pair_axis,pair_axis] at a
  exact mul_right_cancel₀ ((map_ne_zero (algebraMap F D)).mpr (d i).ne_zero) a

include axes in
theorem regular (inj : Function.Injective u) : Function.Injective (pairing B d u) :=
  fun _ _ h => inj (separate B d u axes _ _ (fun z => LinearMap.congr_fun h z))

omit [StarRing D] [DecidableEq I] in
include axes in
theorem ext {M : Type} [AddCommGroup M] [Module D M] (r s : (I → D) →ₗ[D] M) (eq : ∀ z, r (u z) = s (u z)) : r = s := by
  apply (b).ext
  intro i
  obtain ⟨z,hz⟩ := axes i
  rw [← hz,eq]

omit [DecidableEq I] in
theorem test_linear (z : I → D) : ∃ φ : (I → D) →ₗ[D] D, ∀ x, φ x = (H).h x z :=
  ⟨{ toFun := fun x => (H).h x z
     map_add' := fun x y => (H).add x y z
     map_smul' := fun a y => (H).mul a y z }, fun _ => rfl⟩

variable (t : I → L) (ht : ∀ i : I, u (t i) = Pi.basisFun D I i)
def extend (g : S) : (I → D) →ₗ[D] (I → D) :=
  LocalIsometry.evaluate (fun i => u (g.val (t i)))

include ht in
theorem extend_dual (g : S) (x : I → D) (z : L) :
    (H).h (extend B d u t g x) (u (g.val z)) = (H).h x (u z) := by
  obtain ⟨p,hp⟩ := test_linear B d (u (g.val z))
  obtain ⟨q,hq⟩ := test_linear B d (u z)
  have h : p.comp (extend B d u t g) = q := by
    apply (b).ext
    intro i
    rw [LinearMap.comp_apply,hp,hq,extend,LocalIsometry.evaluate_basis]
    exact (show (H).h (u (g.val (t i))) (u (g.val z)) = (H).h (u (t i)) (u z)
      from g.property _ _).trans (by rw [ht])
  rw [← hp,← hq,← h,LinearMap.comp_apply]

include ht in
theorem extend_apply (g : S) (x : L) : extend B d u t g (u x) = u (g.val x) := by
  apply separate B d u (fun i => ⟨t i,ht i⟩)
  intro y
  obtain ⟨z,rfl⟩ := g.val.surjective y
  rw [extend_dual B d u t ht]
  exact (show (H).h (u (g.val x)) (u (g.val z)) = (H).h (u x) (u z) from g.property x z).symm

include ht in
theorem extend_preserves (g : S) (x y : I → D) :
    (H).h (extend B d u t g x) (extend B d u t g y) = (H).h x y := by
  obtain ⟨p,hp⟩ := test_linear B d (extend B d u t g x)
  obtain ⟨q,hq⟩ := test_linear B d x
  have h : p.comp (extend B d u t g) = q := by
    apply IntegralRows.ext u (fun i => ⟨t i,ht i⟩)
    intro z
    rw [LinearMap.comp_apply,hp,hq,extend_apply B d u t ht,Form.symm,Form.symm (H) x,
      extend_dual B d u t ht]
  rw [Form.symm,Form.symm (H) y,← hp,← hq,← h,LinearMap.comp_apply]

end
end ACSP.Arithmetic.IntegralRows
