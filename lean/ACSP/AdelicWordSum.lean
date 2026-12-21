import ACSP.RationalWordLift

/-! # Local contributions to a word in the adelic extension -/
namespace ACSP.Kernel
noncomputable section
open Filter Relations CircleExtension
variable {ι R : Type} [Group R] {L : LocalGroups ι}

variable (D : LocalDouble L) (ρ : R →* L.H)

def LocalDouble.localWord (w : FreeGroup R) (v : ι) : Circle :=
  wordSign (D.c v) ((L.factor v).proj.comp ρ) w

theorem LocalDouble.localWord_two (w : FreeGroup R) (v : ι) :
    D.localWord ρ w v + D.localWord ρ w v = 0 :=
  wordSign_two (D.c v) _ (D.two v) _

theorem LocalDouble.localWord_mul (u w : FreeGroup R) :
    D.localWord ρ (u*w) = D.localWord ρ u + D.localWord ρ w -
      D.term (ρ (value R u)) (ρ (value R w)) :=
  funext fun _ => wordSign_mul _ _ _ _

theorem LocalDouble.localWord_inv (x : R) :
    D.localWord ρ (FreeGroup.of x)⁻¹ = D.term (ρ x)⁻¹ (ρ x) := by
  funext v
  simp only [LocalDouble.localWord,wordSign_inv_of,LocalDouble.term,MonoidHom.comp_apply,map_inv]

theorem LocalDouble.word_support (w : FreeGroup R) :
    Function.HasFiniteSupport (D.localWord ρ w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    apply Set.finite_empty.subset
    intro v hv
    exact False.elim (hv (by simp [LocalDouble.localWord,wordSign_one]))
  | of x =>
    apply Set.finite_empty.subset
    intro v hv
    exact False.elim (hv (by simp [LocalDouble.localWord,wordSign_of]))
  | inv_of x _ =>
    rw [D.localWord_inv]
    exact D.support _ _
  | mul x y hx hy =>
    rw [D.localWord_mul]
    exact (hx.add hy).sub (D.support _ _)

theorem LocalDouble.word_sum [Countable ι] (w : FreeGroup R) :
    wordSign D.adelic ρ w = ∑ᶠ v, D.localWord ρ w v := by
  induction w using FreeGroup.induction_on with
  | one => simp [LocalDouble.localWord,wordSign_one]
  | of x => simp [LocalDouble.localWord,wordSign_of]
  | inv_of x _ =>
    rw [wordSign_inv_of,D.localWord_inv]
    rfl
  | mul x y hx hy =>
    rw [wordSign_mul,hx,hy,D.localWord_mul]
    have a := D.word_support ρ x
    have b := D.word_support ρ y
    simp only [Pi.sub_apply]
    rw [finsum_sub_distrib (a.add b) (D.support _ _)]
    simp only [Pi.add_apply]
    rw [finsum_add_distrib a b]
    rfl

end
end ACSP.Kernel
