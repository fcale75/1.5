import ACSP.ScaledWeil
import ACSP.MetaplecticSlice

/-!
# The complementary Sp₄ in characteristic two

The Jacobi subgroup uses twice the central coordinate of the
normalized Schrödinger model. After this change of coordinates the
local action itself supplies the comparison on the slice.
-/
namespace ACSP.Sp.Parameter.Base
open Matrix Weil Jacobi
open scoped Matrix
noncomputable section
variable {k P : Type} [Field k] [NontriviallyNormedField P] [CharZero P] {ψ : P → kˣ}
    {O : Subring P} (D : Base O ψ) (lc : IsLocallyConstant ψ) (c : Pˣ)

theorem compare (v : Four P) (t : P) :
    schrodinger lc c.val v t = Parameter.S (D.lc (2*c.val)) v (t/2) := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext x
  rw [schrodinger_apply]
  change _ = (ψ (2*c.val * (t/2 + left v ⬝ᵥ (x - (2:P)⁻¹ • right v))) : k) * f.val (x-right v)
  have e : c.val * (t + 2 * (left v ⬝ᵥ x) - (left v ⬝ᵥ right v)) =
      2*c.val * (t/2 + left v ⬝ᵥ (x - (2:P)⁻¹ • right v)) := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring
  rw [e]

variable [ProperSpace P] [CharP k 2]

def two : WeilCover lc c.val (GroupSp (Fin 2) P) where
  p := MonoidHom.id _
  σ := 1
  cover := Cover.identity _
  ω := D.action (0 : Fin 2) c
  smooth := D.smooth _ _
  neg f := by
    rw [map_one]
    change f = -f
    rw [eq_neg_iff_add_eq_zero,← two_smul k,show (2:k) = 0 from CharTwo.two_eq_zero,zero_smul]
  covariance g v t := by
    rw [D.compare lc c,D.compare lc c]
    exact D.covariance _ c g v (t/2)
  shear B h := ⟨_,rfl,D.shear _ c B h⟩
  changeVars _ A := ⟨_,rfl,D.levi _ c A⟩

theorem topology (I P : Type) [Fintype I] [DecidableEq I] [NontriviallyNormedField P] :
    IsTopologicalGroup (GroupSp I P) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
      continuous_const

end
end ACSP.Sp.Parameter.Base
