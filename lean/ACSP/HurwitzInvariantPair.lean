import ACSP.HurwitzWeilFormulas

/-!
# Invariance of the pairing on all functions

The subgroup preserving the pairing contains all upper shears
and the three coordinate exchanges. Thus checking their explicit
formulas suffices for the full symplectic group.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

namespace Formulas
variable (D E : Formulas F k) (c : F) (nc : c ≠ 0)
    (opp : ∀ a, D.ψ (c^2 * a) = E.ψ (-a)) [CharP k 2] (odd : Odd (Fintype.card F))

def pair (c : F) (u v : Functions F k) := ∑ x, rescale c u x * v x

def preserving : Subgroup J₃ where
  carrier := {g | ∀ u v, pair c (D.Ω g u) (E.Ω g v) = pair c u v}
  one_mem' := by
    intro u v
    rw [map_one,map_one]
    rfl
  mul_mem' := by
    intro g h a b u v
    rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,a _ _,b _ _]
  inv_mem' := by
    intro g a u v
    have h := a (D.Ω g⁻¹ u) (E.Ω g⁻¹ v)
    rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
      mul_inv_cancel,map_one,map_one] at h
    exact h.symm

include nc opp odd in
theorem invariant (g : J₃) (u v : Functions F k) :
    pair c (D.Ω g u) (E.Ω g v) = pair c u v := by
  have all : D.preserving E c = ⊤ := by
    apply generate
    · intro B h a b
      rw [show D.Ω (upper B h) a = _ from funext (D.shear B h a),
        show E.Ω (upper B h) b = _ from funext (E.shear B h b)]
      exact paired_shear c D.ψ E.ψ opp E.add (quadratic B) (quadratic_scale c B) a b
    intro i a b
    rw [D.fourier,E.fourier]
    exact paired_fourier c nc D.ψ E.ψ opp E.add E.nt odd i a b
  have mem : g ∈ D.preserving E c := by rw [all]; trivial
  exact mem u v

include nc opp odd in
theorem dual {G : Type} [Group G] (π : J₃ →* G) (τ : G →* (S F k) ≃ₗ[k] (S F k))
    (act : ∀ g v, (τ (π g) v).val = E.Ω g v.val) (g : J₃) (u : Functions F k) :
    pull τ (π g) (dot (rescale c (D.Ω g u))) = dot (rescale c u) := by
  apply LinearMap.ext
  intro v
  change pair c (D.Ω g u) (τ (π g) v).val = pair c u v.val
  rw [act,D.invariant E c nc opp odd]

end Formulas

end
end ACSP.Hurwitz.FiniteModel
