import ACSP.LayerPower

/-! # Commutation within a principal quotient and between different places -/
namespace ACSP.Balls
open ClassSet Module Polynomial Matrix OddDivision
noncomputable section
variable {A T k K J : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] [Field K] {Δ : Subgroup T} {e : T →* A} {Γ U : Subgroup A}
    {v : J → OddPlace T k Δ} {m : J → ℕ}


namespace Principal
variable (P : ∀ j, PrincipalMatrices e U (v j) (m j))
    (apart : ∀ i j, i ≠ j → ∀ x y, Commute ((v i).i x) ((v j).i y))


include P in
theorem normalizes (a : Principal v m) : e a.element ∈ Subgroup.normalizer (U : Set A) := by
  rw [element,← (P a.j).onSL a.X a.g a.lev]
  exact (P a.j).norm _

include P in
theorem finite_order (a : Principal v m) :
    IsOfFinOrder (ClassSet.translate K Γ U (e a.element)) := by
  obtain ⟨L,_⟩ := (P a.j).representatives
  have eq : ClassSet.translate K Γ U (e a.element) = L.act (a.X.map (v a.j).red) :=
    LinearMap.ext fun f => (equal_translate (L.agree a.X a.g a.lev) f).symm
  rw [eq]
  exact L.finite_order _

include P apart in
theorem commute (a b : Principal v m) :
    Commute (ClassSet.translate K Γ U (e a.element))
      (ClassSet.translate K Γ U (e b.element)) := by
  by_cases h : a.j = b.j
  · obtain ⟨i,X,g,hg⟩ := a
    obtain ⟨j,Y,t,ht⟩ := b
    change i = j at h
    subst j
    obtain ⟨L,_⟩ := (P i).representatives
    have ex : ClassSet.translate K Γ U (e ((v i).i g)) = L.act (X.map (v i).red) :=
      LinearMap.ext fun f => (equal_translate (L.agree X g hg) f).symm
    have ey : ClassSet.translate K Γ U (e ((v i).i t)) = L.act (Y.map (v i).red) :=
      LinearMap.ext fun f => (equal_translate (L.agree Y t ht) f).symm
    unfold element
    dsimp only
    rw [ex,ey]
    apply LinearMap.ext
    intro f
    rw [End.mul_apply,End.mul_apply,← L.sum,← L.sum,add_comm]
  · have eq : Commute (e a.element) (e b.element) := (apart a.j b.j h a.g b.g).map e
    apply LinearMap.ext
    intro f
    funext c
    rw [End.mul_apply,End.mul_apply,← DoubleCoset.out_eq' c,translate_apply (a.normalizes P),
      translate_apply (b.normalizes P),translate_apply (b.normalizes P),
      translate_apply (a.normalizes P),mul_assoc,mul_assoc,eq.eq]

end Principal

end
end ACSP.Balls

