import ACSP.QuaternionScalarPoints
import Mathlib.LinearAlgebra.SymplecticGroup

/-! # Symplectic matrices and quaternionic rows over a commutative ring

Work over all rings, including rings with nilpotents, to identify the
algebraic group after adjoining a square root.
-/
namespace ACSP.Hermitian.ScalarPoints
open Matrix
open scoped Matrix
noncomputable section

abbrev Vec (I P : Type*) := I ⊕ I → P
abbrev GroupSp (I P : Type*) [Fintype I] [DecidableEq I] [CommRing P] :=
  ↥(symplecticGroup I P)

section
variable {I P : Type*} [Fintype I] [DecidableEq I] [CommRing P]

def act (g : GroupSp I P) (x : Vec I P) := g.val *ᵥ x

theorem act_mul (g h : GroupSp I P) (x : Vec I P) :
    act (g*h) x = act g (act h x) := (mulVec_mulVec _ _ _).symm

@[simp] theorem act_one (x : Vec I P) : act 1 x = x := one_mulVec x

def form (x y : Vec I P) : P := x ⬝ᵥ J I P *ᵥ y

theorem form_pair (x y u v : I → P) :
    form (Sum.elim x y) (Sum.elim u v) = -(x ⬝ᵥ v) + y ⬝ᵥ u := by
  simp [form,J,fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type,neg_mulVec,Finset.sum_neg_distrib]

theorem preserved (g : GroupSp I P) (x y : Vec I P) :
    form (act g x) (act g y) = form x y := by
  unfold act form
  rw [← vecMul_transpose,dotProduct_mulVec (x ᵥ* g.valᵀ),← dotProduct_mulVec,
    ← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    SymplecticGroup.mem_iff'.mp g.property]

theorem eq_of_act {g h : GroupSp I P} (eq : ∀ x, act g x = act h x) : g = h := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact eq _

end

variable {P D V I : Type*} [CommRing P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V}

structure RowModel (H : Form D V) (P I : Type*) [CommRing P] [Fintype I] [DecidableEq I] where
  δ : D ≃+* Matrix (Fin 2) (Fin 2) P
  rows : V ≃+ (Fin 2 → Vec I P)
  scalar : ∀ a x i, rows (a • x) i = ∑ j, δ a i j • rows x j
  pairing : ∀ x y u v, H.h x y = H.h u v ↔
    ∀ i j, form (rows x i) (rows y j) = form (rows u i) (rows v j)

namespace RowModel
variable (R : RowModel H P I)

def actLinear (g : GroupSp I P) : Vec I P →ₗ[P] Vec I P := Matrix.toLin' g.val

def lift (g : GroupSp I P) : V →ₗ[D] V where
  toFun x := R.rows.symm (fun i => act g (R.rows x i))
  map_add' x y := by
    apply R.rows.injective
    rw [map_add,map_add,R.rows.apply_symm_apply,R.rows.apply_symm_apply,R.rows.apply_symm_apply]
    funext i
    exact mulVec_add _ _ _
  map_smul' a x := by
    apply R.rows.injective
    funext i
    rw [R.rows.apply_symm_apply,R.scalar,RingHom.id_apply,R.scalar,R.rows.apply_symm_apply]
    exact (map_sum (actLinear g) _ _).trans
      (Finset.sum_congr rfl fun j _ => map_smul (actLinear g) _ _)

theorem lift_rows (g : GroupSp I P) (x : V) (i : Fin 2) :
    R.rows (R.lift g x) i = act g (R.rows x i) :=
  congrFun (R.rows.apply_symm_apply _) i

theorem lift_mul (g h : GroupSp I P) :
    (R.lift g).comp (R.lift h) = R.lift (g*h) := by
  apply LinearMap.ext
  intro x
  apply R.rows.injective
  funext i
  rw [LinearMap.comp_apply,lift_rows,lift_rows,lift_rows,act_mul]

theorem lift_one : R.lift 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply R.rows.injective
  funext i
  rw [lift_rows,act_one,LinearMap.id_apply]

def action : GroupSp I P →* H.group where
  toFun g := ⟨LinearEquiv.ofLinearMap (R.lift g) (R.lift g⁻¹)
    (by rw [lift_mul,mul_inv_cancel,lift_one]) (by rw [lift_mul,inv_mul_cancel,lift_one]),by
      intro x y
      apply (R.pairing _ _ _ _).mpr
      intro i j
      change form (R.rows (R.lift g x) i) (R.rows (R.lift g y) j) = _
      rw [lift_rows,lift_rows,preserved]⟩
  map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective R.lift_one)
  map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (R.lift_mul g h).symm)

theorem action_rows (g : GroupSp I P) (x : V) (i : Fin 2) :
    R.rows ((R.action g).val x) i = act g (R.rows x i) := R.lift_rows g x i

theorem injective : Function.Injective R.action := by
  intro g h e
  apply eq_of_act
  intro v
  obtain ⟨x,hx⟩ := R.rows.surjective (fun _ => v)
  have a := R.action_rows g x 0
  rw [e,R.action_rows,hx] at a
  exact a.symm

end RowModel
end
end ACSP.Hermitian.ScalarPoints

