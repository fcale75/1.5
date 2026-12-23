import ACSP.HurwitzConjugateModel

/-!
# The other additive character

Frobenius takes the square twist for one additive character
to the first twist for its conjugate. The untwisted calculation
is preserved. Both assertions use only additive transport of
cocycles and primitives.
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


open LevelSpace Words CentralRestriction LevelCharacters groupCohomology Presentation
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D E : Formulas F k)

omit [CharP k 2] in
theorem transport_primitives (V W : Rep.{0} k H) (e : V ≃+ W)
    (act : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) (all : AllPrincipal V) : AllPrincipal W := by
  intro c hc
  have h (g a : H) : e.symm (c (g*a)) = V.ρ g (e.symm (c a)) + e.symm (c g) := by
    apply e.injective
    rw [map_add,act,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,hc]
  obtain ⟨x,hx⟩ := all (fun g => e.symm (c g)) h
  exact ⟨e x,fun g => by rw [← act,← map_sub,← hx,e.apply_symm_apply]⟩

omit [N.Normal] in
theorem conjugate_primitives (r : k ≃+* k)
    (rel : ∀ a, r (D.ψ a : k) = (E.ψ a : k)) (χ η : H →* k)
    (tw : ∀ g, r (χ g) = η g)
    (all : AllPrincipal (R.coefficients (evenAction C D) χ)) :
    AllPrincipal (R.coefficients (evenAction C E) η) := by
  apply transport_primitives _ _ (changeEven r) _ all
  intro g v
  change Y F k at v
  change changeEven r (χ g • evenAction C D (R.p g) v) =
    η g • evenAction C E (R.p g) (changeEven r v)
  rw [change_scale,tw,change_even_action D E r rel]

def Conjugate := ∀ a, (D.ψ a : k)^2 = (E.ψ a : k)

variable [PerfectRing k 2] (rel : Conjugate D E)

omit [N.Normal] in
include rel in
theorem other_plain (all : AllPrincipal (R.coefficients (evenAction C D) 1)) :
    AllPrincipal (R.coefficients (evenAction C E) 1) :=
  conjugate_primitives R C D E (frobeniusEquiv k 2) rel 1 1 (fun _ => map_one _) all

omit [N.Normal] in
include rel in
theorem other_twist (t : k) (root : t^2+t+1 = 0)
    (all : AllPrincipal (R.coefficients (evenAction C D) ((character t root)^2))) :
    AllPrincipal (R.coefficients (evenAction C E) (character t root)) := by
  apply conjugate_primitives R C D E (frobeniusEquiv k 2) rel _ _ _ all
  intro g
  rw [MonoidHom.pow_apply]
  change ((t ^ (cubic g).toAdd.val)^2)^2 = t ^ (cubic g).toAdd.val
  rw [← pow_mul,pow_right_comm,show 2 * 2 = 3 + 1 by decide,pow_succ,cube_scalar t root,one_mul]

omit [CharP k 2] [PerfectRing k 2] in
theorem opposite_three (D E : Formulas (ZMod 3) k) (h : Conjugate D E) :
    ∀ a, D.ψ a = E.ψ (-a) := by
  intro a
  apply Units.ext
  rw [← h,sq,← Units.val_mul,← D.add,show -a + -a = a from
    (show ∀ b : ZMod 3, -b + -b = b by decide) a]


end
end ACSP.Hurwitz.FiniteModel
