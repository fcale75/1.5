import ACSP.HurwitzProjectiveCocycle
import ACSP.HurwitzFourierAxes

/-!
# The three coordinate tests on the projective quotient at three

The two characters are inverses. Evaluation at each axis pairs
to one with the cocycle for the corresponding exchange.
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


theorem embedding_ne [DecidableEq F] (C : CentralQuotient F G) (c : F) (nc : c ≠ 0) :
    embedding (k := k) C c ≠ 0 := by
  have := simple_nontrivial (k := k) C
  obtain ⟨v,hv⟩ := exists_ne (0 : S F k)
  intro h
  have u : includeS F k v ∈ (embedding C c).range := by
    rw [embedding_range C c nc]
    exact ⟨_,rfl⟩
  rw [h,LinearMap.range_zero,Submodule.mem_bot] at u
  exact hv (Subtype.ext (congrArg (fun y : Y F k => y.val) u))

open Inflation
local notation "K" => ZMod 3
variable (C : CentralQuotient K G) (D E : Formulas K k)
    (opp : ∀ a, D.ψ a = E.ψ (-a))
    (gen : Generates (simpleAction C E) (originClass C E))

include opp gen in
theorem axes : Nonempty (Axes (simpleAction C E) (evenAction C D)
    (fun i => C.π (exchange K i))) := by
  refine ⟨⟨embedding C (1 : K),embedding_ne C 1 one_ne_zero,
    embedding_equivariant C D E 1 one_ne_zero (by simpa using opp),
    axisEval,?_,point K k,?_,originClass C E,?_,gen⟩⟩
  · intro i
    apply LinearMap.ext
    intro v
    change (simpleAction C E (C.π (exchange K i)) v).val (axisPoint i) = v.val (axisPoint i)
    rw [simple_apply,E.fourier,axis_invariant E.ψ E.add E.nt]
  · intro i
    have id (u : Functions K k) : rescale (1 : K) u = u := by
      funext x
      rw [rescale_apply,one_smul]
    have ev : axisEval (k := k) i = dot (rescale (1 : K) (Pi.single (axisPoint i) 1)) := by
      rw [id]
      exact LinearMap.ext fun v => (dot_single (axisPoint i) v).symm
    apply Subtype.ext
    change (evenAction C D (C.π (exchange K i)) (point K k)).val - delta K k = _
    rw [even_apply,D.fourier,ev,embedding_dot C 1 one_ne_zero]
    exact axis_pair D.ψ D.add i
  intro i
  change (originClass C E (C.π (exchange K i))).val (axisPoint i) = 1
  rw [origin_apply,ProductCohomology.diff,E.fourier]
  exact axis_mass E.ψ E.add i


end
end ACSP.Hurwitz.FiniteModel
