import ACSP.HurwitzRank

/-!
# Evaluation on two generators

Suppose evaluation agrees on the two values of every coboundary.
Assume one can prescribe that common value, and can also realize
every pair (0,y) by a cocycle. Then the two origin equations are
independent on cocycles. A lower bound on the relation rank suffices
to prove that the difference of the two values detects cohomology.
-/
namespace ACSP.Hurwitz.Words
open Module Presentation groupCohomology
noncomputable section

variable {k : Type} [Field k] {X Z T : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
    [AddCommGroup T] [Module k T]

theorem extra_rank [FiniteDimensional k X] (R : X →ₗ[k] Z) (E : X →ₗ[k] T)
    (sur : Function.Surjective (E.domRestrict R.ker)) :
    finrank k (R.prod E).range = finrank k R.range + finrank k T := by
  have h := (E.domRestrict R.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,
    ← Submodule.finrank_map_subtype_eq R.ker,
    LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype] at h
  have e := (R.prod E).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at e
  have := R.finrank_range_add_finrank_ker
  omega

variable (V : Rep.{0} k H) (ev : V →ₗ[k] T)

def originPair : (Gen → V) →ₗ[k] (T × T) :=
  (ev.comp (LinearMap.proj false)).prod (ev.comp (LinearMap.proj true))

def differenceAtZero : (stack V).ker →ₗ[k] T :=
  ((ev.comp (LinearMap.proj true)) - (ev.comp (LinearMap.proj false))).domRestrict _

def cob : V →ₗ[k] (stack V).ker :=
  ((evaluate V).comp (principal V)).codRestrict _ (by
    intro x
    rw [stack_kernel,← range_evaluate]
    exact ⟨principal V x,rfl⟩)

theorem cob_injective (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    Function.Injective (cob V) := by
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  have e := LinearMap.mem_ker.mp hx
  have a : V.ρ A x - x = 0 := congrFun (congrArg Subtype.val e) false
  have b : V.ρ B x - x = 0 := congrFun (congrArg Subtype.val e) true
  exact free x (sub_eq_zero.mp a) (sub_eq_zero.mp b)

theorem two_values
    (same : ∀ v : V, ev (V.ρ A v) = ev (V.ρ B v))
    (diag : ∀ y, ∃ v : V, ev (V.ρ A v - v) = y)
    (lift : ∀ y, ∃ z : (stack V).ker, ev (z.val false) = 0 ∧ ev (z.val true) = y) :
    Function.Surjective ((originPair V ev).domRestrict (stack V).ker) := by
  rintro ⟨a,b⟩
  obtain ⟨v,hv⟩ := diag a
  obtain ⟨z,hz,hw⟩ := lift (b-a)
  refine ⟨cob V v + z, Prod.ext ?_ ?_⟩
  · change ev ((V.ρ A v - v) + z.val false) = a
    rw [map_add,hv,hz,add_zero]
  change ev ((V.ρ B v - v) + z.val true) = b
  rw [map_add,hw,map_sub,← same,← map_sub,hv,add_sub_cancel]

theorem rank_and_kernel [FiniteDimensional k V] [FiniteDimensional k T]
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0)
    (same : ∀ v : V, ev (V.ρ A v) = ev (V.ρ B v))
    (lift : ∀ y, ∃ z : (stack V).ker, ev (z.val false) = 0 ∧ ev (z.val true) = y)
    (lower : finrank k V ≤ finrank k (stack V).range + finrank k T) :
    finrank k (stack V).range + finrank k T = finrank k V ∧
      (differenceAtZero V ev).ker = (cob V).range := by
  have sur : Function.Surjective (differenceAtZero V ev) := by
    intro y
    obtain ⟨z,e,f⟩ := lift y
    exact ⟨z,show ev (z.val true) - ev (z.val false) = y by rw [e,f,sub_zero]⟩
  have inc : (cob V).range ≤ (differenceAtZero V ev).ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change ev (V.ρ B x - x) - ev (V.ρ A x - x) = 0
    rw [map_sub,map_sub,same,sub_self]
  have le := Submodule.finrank_mono inc
  have eq := LinearMap.finrank_range_of_inj (cob_injective V free)
  have s := (differenceAtZero V ev).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at s
  have e := (stack V).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    show Fintype.card Gen = 2 by decide] at e
  exact ⟨by omega,(Submodule.eq_of_le_of_finrank_eq inc (by omega)).symm⟩

end
end ACSP.Hurwitz.Words
