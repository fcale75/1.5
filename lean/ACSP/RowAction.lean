import ACSP.SplitTopology
import ACSP.Transvections

/-!
# From symplectic matrices to quaternionic isometries

In the split algebra each quaternion is a two by two matrix.
Regroup the entries of a quaternionic vector into two rows.
The alternating pairings of the rows determine the Hermitian form.
-/
namespace ACSP.Hermitian
open Matrix Sp
open scoped Matrix
noncomputable section

variable {P D V I : Type*} [Field P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V}

structure RowModel (H : Form D V) (P I : Type*) [Field P] [Fintype I] [DecidableEq I] where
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
end ACSP.Hermitian
