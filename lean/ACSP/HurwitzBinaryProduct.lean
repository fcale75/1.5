import ACSP.HurwitzBinaryPlanes

/-! # Uniqueness makes the lifts of the factors commute -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

namespace Extension
variable {p : E →* G} (X : Extension p k)

include X in
omit [CharP k 2] in
theorem product {M : Type} [Group M] (no : NoAdd L k) (f : L × M →* G)
    (l : Lifts p (f.comp (MonoidHom.inl L M)))
    (r : Lifts p (f.comp (MonoidHom.inr L M))) : Lifts p f := by
  obtain ⟨s,hs⟩ := l
  obtain ⟨t,ht⟩ := r
  have comm (y : M) (x : L) : Commute (t y) (s x) := by
    apply X.commutes no s _ x
    intro a
    rw [ht,hs,MonoidHom.comp_apply,MonoidHom.comp_apply]
    apply Commute.map
    change (1,y) * (a,1) = (a,1) * (1,y)
    simp
  have hom (x y : L × M) : s (x*y).1 * t (x*y).2 = s x.1 * t x.2 * (s y.1 * t y.2) := by
    change s (x.1*y.1) * t (x.2*y.2) = _
    rw [map_mul,map_mul,mul_assoc,mul_assoc,(comm x.2 y.1).left_comm]
  refine ⟨MonoidHom.mk' (fun x => s x.1 * t x.2) hom,?_⟩
  · rintro ⟨a,b⟩
    change p (s a * t b) = _
    rw [map_mul,hs,ht,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul]
    exact congrArg f (show (a,1) * (1,b) = (a,b) by simp)

include X in
omit [CharP k 2] in
theorem intertwine (no : NoAdd L k) {s t : L →* E} {a : E}
    (h : ∀ x, p a * p (s x) = p (t x) * p a) (x : L) : a * s x = t x * a := by
  have eq : (MulAut.conj a).toMonoidHom.comp s = t := by
    apply X.unique no
    intro l
    change p (a * s l * a⁻¹) = _
    rw [map_mul,map_mul,map_inv,h,mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp
    (show a * s x * a⁻¹ = t x from DFunLike.congr_fun eq x)

end Extension
end
end ACSP.Hurwitz.Multiplier
