import ACSP.HurwitzPlainGeneration

/-!
# Inflation for one character suffices

Apply Frobenius to cochains. Both the cocycle condition and
the existence of a primitive are carried to their counterparts
for the other additive character.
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

open Inflation ProductCohomology

def changeSimple (r : k ≃+* k) : S F k ≃+ S F k where
  toFun f := ⟨changeValues r f.val,(congrArg r f.property.1).trans (map_zero r),
    fun x => congrArg r (f.property.2 x)⟩
  invFun f := ⟨changeValues r.symm f.val,(congrArg r.symm f.property.1).trans (map_zero r.symm),
    fun x => congrArg r.symm (f.property.2 x)⟩
  left_inv f := Subtype.ext (funext fun x => r.symm_apply_apply (f.val x))
  right_inv f := Subtype.ext (funext fun x => r.apply_symm_apply (f.val x))
  map_add' f h := Subtype.ext (map_add (changeValues r) f.val h.val)

omit [N.Normal] in
theorem conjugate_inflation [PerfectRing k 2] (rel : Conjugate D E)
    (inj : InjectiveTwo (simpleAction C D) R.p) :
    InjectiveTwo (simpleAction C E) R.p := by
  let σ := changeSimple (F := F) (frobeniusEquiv k 2)
  have act (g : G) (x : S F k) :
      σ (simpleAction C D g x) = simpleAction C E g (σ x) := by
    obtain ⟨a,rfl⟩ := C.onto g
    apply Subtype.ext
    change changeValues (frobeniusEquiv k 2) (simpleAction C D (C.π a) x).val = _
    rw [simple_apply,simple_apply]
    exact change_action D E (frobeniusEquiv k 2) rel a x.val
  rintro β coc ⟨c,h⟩
  let b (x y : G) := σ.symm (β x y)
  have two : Two (simpleAction C D) b := by
    intro x y z
    apply σ.injective
    simp only [map_add,act,b,σ.apply_symm_apply,coc x y z]
  have bd (x y : H) : b (R.p x) (R.p y) =
      boundary ((simpleAction C D).comp R.p) (fun a => σ.symm (c a)) x y := by
    apply σ.injective
    simp only [b,σ.apply_symm_apply,h,boundary,MonoidHom.comp_apply,map_sub,map_add,act]
  obtain ⟨d,hd⟩ := inj b two ⟨_,bd⟩
  refine ⟨fun g => σ (d g),fun x y => ?_⟩
  have e := congrArg σ (hd x y)
  simpa only [b,σ.apply_symm_apply,boundary,map_sub,map_add,act] using e

omit [N.Normal] in
theorem inflation_of_planes {A B L P T X : Type} [Group A] [Group B] [Group L]
    [Group P] [Group T] [Group X] [Finite J₃] (planes : Planes D.Ω A B L P T X)
    (lift : X →* H) (outer : ∀ u, R.p (lift u) = C.π (planes.ι (planes.outer.q u))) :
    InjectiveTwo (simpleAction C D) R.p := by
  apply inflation_two planes _ C.π C.onto (simple_apply C D) C.two _ R.p lift outer
  intro a ha g
  rcases (C.ker a).mp ha with rfl|rfl
  · rw [one_mul,mul_one]
  exact (negation_central g).symm

theorem exclude_simple (inj : InjectiveTwo (simpleAction C D) R.p)
    (all : AllPrincipal (R.coefficients (evenAction C D) 1)) :
    Subsingleton (maps (R.coefficients (simpleAction C D) 1) N) := by
  apply R.exclude_level (simpleAction C D) inj (Y := R.coefficients (evenAction C D) 1)
    (includeS F k) inclusion_injective _ _ all
  · intro g x
    change _ = (1 : k) • evenAction C D (R.p g) (includeS F k x)
    rw [one_smul,equiv]
    rfl
  intro n y
  change Y F k at y
  change (1 : k) • evenAction C D (R.p n.val) y = y
  rw [one_smul,MonoidHom.mem_ker.mp n.property,map_one]
  rfl


end
end ACSP.Hurwitz.FiniteModel
