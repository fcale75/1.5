import ACSP.TheoremBExceptionalRank

/-! # The local automorphisms really are scalar extensions of the Jordan action -/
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


include dim nd in
theorem automorphism_unique (g : G) (h : H)
    (act : ∀ x : J, h.val (E x) = E (g.val x)) :
    h = e.automorphism S T u dim nd g := by
  apply Subtype.ext
  have eq : h.val.toLinearMap = (e.automorphism S T u dim nd g).val.toLinearMap :=
    e.matrix_ext S T u dim nd fun x => (act x).trans (e.automorphism_apply S T u dim nd g x).symm
  exact LinearEquiv.ext fun x => LinearMap.congr_fun eq x

omit [Nontrivial V] [Nontrivial O] [FiniteDimensional F V] [CharZero F] [CharZero K] in
theorem jordan_extension (x y : J) : E (jordan x y) = jordan (E x) (E y) := by
  apply Subtype.ext
  ext i j
  rw [entry,jordan_apply,jordan_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,
    Matrix.mul_apply,Matrix.mul_apply,map_smulₛₗ,map_add,map_sum,map_sum]
  simp only [map_inv₀,map_ofNat,entry,e.mul]

end
end ACSP.Cayley.Composition.Extension
