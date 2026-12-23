import Covariance

/-! # Transport of a genuine double cover to the coefficient field of Theorem A -/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix Weil
noncomputable section
attribute [local instance] forwardPair reversePair
set_option maxHeartbeats 1200000

variable {I K P G : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [NontriviallyNormedField P] [Group G] (e : I ≃ K)

theorem change_injective : Function.Injective (change (P := P) e) := by
  intro g h he
  have a := congrArg Subtype.val he
  apply Subtype.ext
  ext i j
  obtain ⟨u,rfl⟩ := (switch e).surjective i
  obtain ⟨w,rfl⟩ := (switch e).surjective j
  exact congrArg (fun m => m u w) a

variable {E : Type} [NormedField E] [IsUltrametricDist E]

structure DoubleCover (q : G →* GroupSp I P) (π : G →* Test E I P ≃ₗ[E] Test E I P)
    (z : G) : Prop where
  distinct : z ≠ 1
  kernel : ∀ g, q g = 1 ↔ g = 1 ∨ g = z
  genuine : ∀ f, π z f = -f

def Realized (I : Type) [Fintype I] [DecidableEq I]
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t))) : Prop :=
  ∃ (H : Type) (_ : Group H) (q : H →* GroupSp I P)
    (π : H →* Test E I P ≃ₗ[E] Test E I P) (z : H), SignedAction lc q π ∧ DoubleCover q π z

include e in
theorem of_complex {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t))) (ι : E ≃+* ℂ) (p : G →* GroupSp K P)
    (π : G →* Test ℂ K P ≃ₗ[ℂ] Test ℂ K P) (z : G)
    (onto : Function.Surjective p) (dist : z ≠ 1)
    (ker : ∀ g, p g = 1 ↔ g = 1 ∨ g = z)
    (neg : ∀ f, π z f = -f)
    (cov : ∀ (g : G) (v : Vec K P) (f h : Test ℂ K P), h.val =
      operator (character ι (reduce (algebraMap (Hecke.integers E) E) χ)) v (f : Test ℂ K P).val →
      (π g h).val = operator (character ι (reduce (algebraMap (Hecke.integers E) E) χ))
        (act (p g) v) (π g f).val) : Realized (E := E) (P := P) I lc := by
  let b := transportEquiv (P := P) e ι
  let q := (change e).comp p
  let ρ := (back b).comp π
  have hker : ∀ g, q g = 1 ↔ g = 1 ∨ g = z := by
    intro g
    change (change e) (p g) = 1 ↔ _
    rw [← map_one (change (P := P) e), (change_injective e).eq_iff, ker]
  have hz : ∀ f, ρ z f = -f := by
    intro f
    apply b.injective
    change b (back b (π z) f) = _
    rw [back_apply, neg, map_neg]
  refine ⟨G, inferInstance, q, ρ, z, ⟨(change_onto e).comp onto, ?_,
    transport_covariance e ι (reduce_lc (algebraMap (Hecke.integers E) E) lc) p π cov⟩, dist, hker, hz⟩
  intro g hg f
  rcases (hker g).mp hg with rfl|rfl
  · left
    rw [map_one]
    rfl
  · exact Or.inr (hz f)


end
end ACSP.Sp.Parameter.ClassicalModel
#print axioms ACSP.Sp.Parameter.ClassicalModel.of_complex
