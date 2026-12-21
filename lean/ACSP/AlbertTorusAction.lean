import ACSP.AlbertSplitLine
import ACSP.PlaneTrace

/-! # The scalar torus as a subgroup of the Albert automorphism group -/
namespace ACSP.Cayley.Double.ScalarConjugation
noncomputable section
variable {K O : Type} [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    (d : Kˣ) (S : ScalarStar K O)

theorem identifySpace :
    space (weights d) S = hermitian ![1,1,(RingHom.id K) d.val] S := by
  have eq (i : Fin 3) : (weights d i).val = ![(1:K),1,(RingHom.id K) d.val] i := by
    fin_cases i <;> rfl
  apply Submodule.ext
  intro x
  change SelfAdjoint (weights d) x ↔ symmetric _ x
  simp only [SelfAdjoint,symmetric,eq]

variable [IsScalarTower K O O] [SMulCommClass K O O]

namespace SplitLine
variable {d} (L : SplitLine d.val)
local notation "E" => LinearEquiv.ofEq _ _ (identifySpace d S)
local notation "a" => L.action (RingHom.id K) S

def torus : Kˣ →* automorphisms (weights d) S where
  toFun u := ⟨(E).trans (((a) u).trans (E).symm),by
    intro x
    apply Subtype.ext
    exact L.square (RingHom.id K) S u ((E) x) ((E) (sq x)) rfl⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (E).symm ((a) 1 ((E) x)) = x
    rw [map_one]
    exact (E).symm_apply_apply x
  map_mul' u v := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (E).symm ((a) (u*v) ((E) x)) =
      (E).symm ((a) u ((E) ((E).symm ((a) v ((E) x)))))
    rw [LinearEquiv.apply_symm_apply,map_mul,LinearEquiv.mul_apply]

theorem torus_injective (l : O →ₗ[K] K) (one : l 1 = 1) :
    Function.Injective (L.torus S) := by
  intro u v e
  apply L.faithful (RingHom.id K) S l one
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (E).surjective y
  apply (E).symm.injective
  exact congrArg (fun g : automorphisms (weights d) S => g.val x) e

theorem composition_injective [CharZero K] [Nontrivial O] (M : Composition K O) :
    Function.Injective (L.torus M.scalar) := by
  apply L.torus_injective M.scalar M.realPart
  change M.re 1 = 1
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  apply smul_left_injective K (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← M.trace,star_one,mul_one,two_smul]

end SplitLine
end
end ACSP.Cayley.Double.ScalarConjugation
