import ACSP.HurwitzFiveBlocks

/-!
# The extra row from the inverse action on the point mass

A vector of the extension is determined by its projection to
the even model and its coefficient on the fixed line. On the
lower submodule this coefficient is evaluation at the origin.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


def lineEntry : Extra F k →ₗ[k] k :=
  ((S F k).liftQ (LinearMap.proj (0 : Space F)) (fun _ hf =>
    LinearMap.mem_ker.mpr hf.1)).comp (LinearMap.fst k _ _)

omit [Fintype F] [CharP k 2] in
theorem entry_lower (u : Functions F k) : lineEntry (lowerMap F k u) = u 0 := rfl

omit [Fintype F] [CharP k 2] in
theorem entry_line : lineEntry (extraLine F k) = 1 := delta_zero

omit [Fintype F] in
theorem extra_ext (v w : Extra F k) (even : projectEven v = projectEven w)
    (entry : lineEntry v = lineEntry w) : v = w := by
  apply sub_eq_zero.mp
  have h : projectEven (v-w) = 0 := by rw [map_sub,even,sub_self]
  have z : lineEntry (v-w) = 0 := by rw [map_sub,entry,sub_self]
  have top : topMap F k (v-w) = 0 := by rw [← at_zero,h]; rfl
  generalize v - w = x at h z top ⊢
  obtain ⟨x,a⟩ := x
  change a = 0 at top
  subst a
  obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective x
  change projectEven (lowerMap F k f) = 0 at h
  have m : symmetrize F k f = 0 := (project_lower f).symm.trans
    (congrArg (fun u : Y F k => u.val) h)
  exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨z,(norm_zero _).mp m⟩) rfl

variable (C : CentralQuotient F G) (D : Formulas F k)
variable (E : Formulas F k) (opp : ∀ a, D.ψ a = E.ψ (-a))

include C opp in
theorem inverse_mass (g : J₃) (u : Functions F k) :
    lineEntry (lowerMap F k (D.Ω g u)) =
      ∑ x, u x * (evenAction C E (C.π g)⁻¹ (point F k)).val x := by
  classical
  have h := D.invariant E 1 one_ne_zero (by simpa using opp) C.odd g u (E.Ω g⁻¹ (delta F k))
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
  change Formulas.pair 1 (D.Ω g u) (delta F k) = _ at h
  rw [entry_lower,← map_inv,even_apply]
  change D.Ω g u 0 = ∑ x, u x * E.Ω g⁻¹ (delta F k) x
  simpa [Formulas.pair,rescale_apply,delta] using h

include C opp in
theorem inverse_single [DecidableEq F] (g : J₃) (x : Space F) :
    lineEntry (lowerMap F k (D.Ω g (Pi.single x 1))) =
      (evenAction C E (C.π g)⁻¹ (point F k)).val x := by
  rw [inverse_mass C D E opp]
  simp [Pi.single_apply]


end
end ACSP.Hurwitz.FiniteModel
