import ACSP.InvertedQuotients
import ACSP.Characters
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Perfectness from the congruence theorems after inverting one place

The group of rational points need not be finitely generated.
A character into ℚ/ℤ has finite image on each finitely generated
subgroup. The congruence theorems therefore kill every such character,
and these characters detect every nonzero element of the abelianization.
-/
namespace ACSP.Arithmetic
open Characters
noncomputable section
variable {ι R : Type} [Group R] {L : LocalGroups ι} {ρ : R →* L.H}

theorem rational_circle_torsion (a : Tor) : IsOfFinAddOrder a := by
  obtain ⟨x⟩ := a
  have : Fact (0 < (1:ℚ)) := ⟨zero_lt_one⟩
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨x,by simp⟩

theorem rational_circle_finite [Group.FG R] (f : R →* Multiplicative Tor) :
    Finite f.range := by
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  obtain ⟨m,pos,hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (rational_circle_torsion x.val.toAdd)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,Subtype.ext ?_⟩
  change x.val ^ m = 1
  exact Multiplicative.toAdd.injective (by rw [toAdd_pow,hm]; rfl)

def GeneratedAt (ρ : R →* L.H) (v : ι) : Prop :=
  ∃ U : OpenSubgroup L.H, Group.FG ((U.toSubgroup ⊔ (L.factor v).incl.range).comap ρ)

theorem perfect_of_inverting [Nonempty ι] (dense : DenseRange ρ)
    (csp : ∀ v, InvertedAt ρ v) (fg : ∀ v, GeneratedAt ρ v) : Group.IsPerfect R := by
  constructor
  rw [← Abelianization.ker_of]
  refine top_unique fun x _ => MonoidHom.mem_ker.mpr ?_
  by_contra ne
  have nonzero : Additive.ofMul (Abelianization.of x) ≠ 0 :=
    fun e => ne (Additive.ofMul.injective e)
  obtain ⟨χ,nz⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero nonzero
  let f := (AddMonoidHom.toMultiplicativeRight (χ : Additive (Abelianization R) →+ Tor)).comp
    Abelianization.of
  apply nz
  apply Multiplicative.ofAdd.injective
  change f x = 1
  refine trivial_on_inverting dense csp f (fun v => ?_) x
  obtain ⟨U,hU⟩ := fg v
  exact ⟨U,rational_circle_finite _⟩

end
end ACSP.Arithmetic
