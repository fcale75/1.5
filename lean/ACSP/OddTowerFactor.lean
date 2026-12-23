import ACSP.OddTowerMultiplier

/-! # Similitudes of equal multiplier induce the same outer automorphism -/
namespace ACSP.Hermitian.Form
variable {F D V : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] (H : Form D V) {s : Fˣ}

theorem similarity_inner (T R : V ≃ₗ[D] V)
    (ht : ∀ x y, H.h (T x) (T y) = s.val • H.h x y)
    (hr : ∀ x y, H.h (R x) (R y) = s.val • H.h x y) :
    ∃ a : H.group, ∀ g, H.similarityAction T ht g = a * H.similarityAction R hr g * a⁻¹ := by
  have mem : T * R⁻¹ ∈ H.group := by
    intro x y
    obtain ⟨x,rfl⟩ := R.surjective x
    obtain ⟨y,rfl⟩ := R.surjective y
    change H.h (T (R.symm (R x))) (T (R.symm (R y))) = _
    rw [R.symm_apply_apply,R.symm_apply_apply,ht,hr]
  refine ⟨⟨_,mem⟩,?_⟩
  intro g
  apply Subtype.ext
  change T * g.val * T⁻¹ = T * R⁻¹ * (R * g.val * R⁻¹) * (T * R⁻¹)⁻¹
  group

end ACSP.Hermitian.Form
