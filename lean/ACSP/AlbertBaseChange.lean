import ACSP.AlbertLinear

/-! # Extension of an automorphism of the Albert algebra

It suffices to check preservation of the polarized square on rational
matrices, since it is linear in each argument.
-/
namespace ACSP.Cayley.Composition.Extension
open Module Matrix Double Double.Entries
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    {d : Fˣ} {b : Kˣ} (S : ScalarStar F V) (T : ScalarStar K O)
    (u : σ (d:F) = (b:K))
local notation "J" => space (weights d) S
local notation "L" => space (weights b) T
local notation "E" => e.mapSpace S T u
variable [CharZero F] [CharZero K] [Nontrivial V] [Nontrivial O]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O]
    [FiniteDimensional F V] (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "H" => automorphisms (weights b) T

def operator (g : G) : L →ₗ[K] L :=
  (e.extend_linear S T u dim nd ((E).comp g.val.toLinearMap)).choose

local notation "op" => e.operator S T u dim nd

theorem operator_apply (g : G) (x : J) : op g (E x) = E (g.val x) :=
  (e.extend_linear S T u dim nd ((E).comp g.val.toLinearMap)).choose_spec x

theorem operator_mul (g h : G) :
    op (g * h) = (op g).comp (op h) := by
  apply e.matrix_ext S T u dim nd
  intro x
  rw [LinearMap.comp_apply,operator_apply,operator_apply,operator_apply]
  rfl

theorem operator_one : op 1 = LinearMap.id := by
  apply e.matrix_ext S T u dim nd
  intro x
  rw [operator_apply]
  rfl

def equiv (g : G) : L ≃ₗ[K] L where
  toLinearMap := op g
  invFun := op g⁻¹
  left_inv x := by
    change ((op g⁻¹).comp (op g)) x = x
    rw [← operator_mul,inv_mul_cancel,operator_one,LinearMap.id_apply]
  right_inv x := by
    change ((op g).comp (op g⁻¹)) x = x
    rw [← operator_mul,mul_inv_cancel,operator_one,LinearMap.id_apply]

omit [FiniteDimensional F V] [Nontrivial V] in
theorem twice_symm (p q : J) : twiceLeft p q = twiceLeft q p := by
  apply Subtype.ext
  rw [twiceLeft_apply,twiceLeft_apply,add_comm]

theorem operator_twice (g : G) (x y : L) :
    op g (twiceLeft x y) = twiceLeft (op g x) (op g y) := by
  have left (a : J) (z : L) : op g (twiceLeft (E a) z) = twiceLeft (op g (E a)) (op g z) := by
    suffices (op g).comp (twiceLeft (E a)) =
        (twiceLeft (op g (E a))).comp (op g) from LinearMap.congr_fun this z
    apply e.matrix_ext S T u dim nd
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_twice,operator_apply,operator_apply,
      operator_apply,← map_twice]
    change E (g.val ((2:F) • jordan a w)) = E ((2:F) • jordan (g.val a) (g.val w))
    rw [map_smul,preserve]
  suffices (op g).comp (twiceLeft x) = (twiceLeft (op g x)).comp (op g) from
    LinearMap.congr_fun this y
  apply e.matrix_ext S T u dim nd
  intro a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,twice_symm T x,twice_symm T (op g x)]
  exact left _ _

omit [Nontrivial O] in
theorem twice_self (x : L) : twiceLeft x x = (2 : K) • sq x := by
  apply Subtype.ext
  rw [twiceLeft_apply,two_smul K,Submodule.coe_add]
  rfl

theorem operator_sq (g : G) (x : L) : op g (sq x) = sq (op g x) := by
  apply smul_right_injective L (two_ne_zero : (2 : K) ≠ 0)
  dsimp only
  rw [← map_smul,← twice_self,← twice_self,operator_twice]

def automorphism : G →* H where
  toFun g := ⟨e.equiv S T u dim nd g,e.operator_sq S T u dim nd g⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x => LinearMap.congr_fun (e.operator_one S T u dim nd) x)
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun x =>
    LinearMap.congr_fun (e.operator_mul S T u dim nd g h) x)

theorem automorphism_apply (g : G) (x : J) :
    (e.automorphism S T u dim nd g).val (E x) = E (g.val x) :=
  e.operator_apply S T u dim nd g x

end
end ACSP.Cayley.Composition.Extension
