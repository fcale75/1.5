import ACSP.QuaternionScale

/-!
# Independent scaling of the two entries

Orthogonalization commutes with independent rescaling. Thus division
depends on the two directions, even when both entries are very small.
-/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra Filter Topology
open scoped Quaternion
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O]
    (C : Composition F O)

theorem norm_smul (c : F) (x : O) : C.norm (c • x) = c ^ 2 * C.norm x := by
  apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
  dsimp only
  rw [← C.norm_eq,C.scalar,smul_mul_assoc,mul_smul_comm,C.norm_eq,
    smul_smul,smul_smul,pow_two,mul_assoc]

variable [CharZero F]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem re_smul (c : F) (x : O) : C.re (c • x) = c * C.re x := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
  apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
  dsimp only
  rw [← C.trace,C.scalar,← smul_add,C.trace,smul_smul,mul_left_comm]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem pure_smul (c : F) (x : O) : C.pure (c • x) = c • C.pure x := by
  rw [pure,pure,C.re_smul,smul_sub,smul_smul]

omit [CharZero F] in
theorem cross_smul (c d : F) (x y : O) :
    let u := C.pure x
    let v := C.pure y
    C.norm (c • u) + C.norm (d • v) - C.norm (c • u + d • v) =
      (c*d) * (C.norm u + C.norm v - C.norm (u+v)) := by
  intro u v
  have pu : star (c • u) = -(c • u) := by rw [C.scalar,C.pure_star,smul_neg]
  have pv : star (d • v) = -(d • v) := by rw [C.scalar,C.pure_star,smul_neg]
  apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
  dsimp only
  rw [← C.cross pu pv,← smul_smul,← C.cross (C.pure_star x) (C.pure_star y),
    smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_smul,mul_comm d c,smul_add]

theorem coefficient_smul {c : F} (hc : c ≠ 0) (d : F) (x y : O) :
    C.coefficient (c • x) (d • y) * c = d * C.coefficient x y := by
  rw [coefficient,coefficient,C.pure_smul,C.pure_smul,C.cross_smul c d x y,C.norm_smul]
  by_cases h : C.norm (C.pure x) = 0
  · simp [h]
  field_simp

theorem second_smul {c : F} (hc : c ≠ 0) (d : F) (x y : O) :
    C.second (c • x) (d • y) = d • C.second x y := by
  rw [second,second,C.pure_smul,C.pure_smul,smul_smul,C.coefficient_smul hc,
    smul_add,smul_smul]

def division (x y : O) : Prop :=
  C.norm (C.pure x) ≠ 0 ∧ C.norm (C.second x y) ≠ 0 ∧
    NoZeroDivisors ℍ[F,-C.norm (C.pure x),-C.norm (C.second x y)]

theorem division_smul {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) {x y : O}
    (h : C.division x y) : C.division (c • x) (d • y) := by
  unfold division
  rw [C.pure_smul,C.second_smul hc,C.norm_smul,C.norm_smul]
  obtain ⟨u,v,div⟩ := h
  refine ⟨mul_ne_zero (pow_ne_zero _ hc) u,mul_ne_zero (pow_ne_zero _ hd) v,?_⟩
  have e₁ : -(c ^ 2 * C.norm (C.pure x)) = -C.norm (C.pure x) * c ^ 2 := by ring
  have e₂ : -(d ^ 2 * C.norm (C.second x y)) = -C.norm (C.second x y) * d ^ 2 := by ring
  let f := change c d hc hd e₁ e₂
  exact f.injective.noZeroDivisors f (map_zero _) (map_mul _)

end
end ACSP.Cayley.Composition
