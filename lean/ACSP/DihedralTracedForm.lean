import ACSP.DihedralQuaternionTrace

/-! # Restriction of scalars for the Hermitian form and its isometries -/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
variable {R B} (M : BaseChange R B)
variable {V : Type} [AddCommGroup V] [Module E V] (H : Form E V)
    [Module D V] (compat : ∀ (x : D) (y : V), x • y = embed M x • y)

def traced : Form D V where
  h x y := transfer R B (H.h x y)
  add x y z := by rw [H.add,map_add]
  mul a x y := by rw [compat,H.mul,transfer_mul]
  symm x y := by rw [H.symm,transfer_conjugate]

def restrictLinear (g : V ≃ₗ[E] V) : V ≃ₗ[D] V where
  toFun := g
  invFun := g.symm
  left_inv := g.symm_apply_apply
  right_inv := g.apply_symm_apply
  map_add' := map_add g
  map_smul' a x := by rw [RingHom.id_apply,compat,compat,map_smul]

def restrictGroup : H.group →* (traced M H compat).group where
  toFun g := ⟨restrictLinear M compat g.val,
    fun x y => congrArg (transfer R B) (g.property x y)⟩
  map_one' := by apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl
  map_mul' _ _ := by apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl

def auxiliary : H.group →* (traced M H compat).addedLine.group :=
  (traced M H compat).addIdentity.comp (restrictGroup M H compat)

theorem auxiliary_apply (g : H.group) (x : V × D) :
    (auxiliary M H compat g).val x = (g.val x.1,x.2) := rfl

theorem auxiliary_injective : Function.Injective (auxiliary M H compat) := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun t : (traced M H compat).addedLine.group => (t.val (x,0)).1) e

def restrictSpace (L : Submodule E V) : Submodule D V where
  carrier := L
  zero_mem' := L.zero_mem
  add_mem' := L.add_mem
  smul_mem' a x hx := by rw [compat]; exact L.smul_mem _ hx

theorem traced_length {x : V} {a : F} (eq : H.h x x = e₀ a) :
    (traced M H compat).h x x = d₀ (T a) :=
  (congrArg (transfer R B) eq).trans (transfer_scalar R B a)

end
end ACSP.Hermitian.Trace
