import ACSP.TwistedDepth

/-!
# Translation at an unrelated prime leaves the depth bound unchanged

The translate of an irreducible space is again irreducible under
the local group. The same norm character works on the translated
vector.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A K : Type} [Group A] [Field K] {Γ U V : Subgroup A} {a : A}


open Weil
variable [TopologicalSpace A] [IsTopologicalGroup A]
    {D N : Type} [Group D] [CommGroup N]
    {j : D →* A} {ν : D →* N} {S : Set D}

theorem depth_translate (comm : ∀ g, Commute a (j g)) {f : A → K}
    (hf : f ∈ twistedDepth j ν S K) : right K a f ∈ twistedDepth j ν S K := by
  let b := right K a
  have eq (g : D) (x : A → K) : b (action K j g x) = action K j g (b x) := by
    funext y
    change x (y*a*j g) = x (y*j g*a)
    rw [mul_assoc,(comm g).eq,mul_assoc]
  have inc : twistedDepth j ν S K ≤ (twistedDepth j ν S K).comap b.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro w ⟨M,hw,st,irr,v,hv,nz,lc,χ,fix⟩
    let W := M.map b.toLinearMap
    have stable : Stable (action K j) W := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨_,st g _ hx,eq g x⟩
    have simple (U : Submodule K (A → K)) (sub : U ≤ W)
        (su : Stable (action K j) U) (ne : U ≠ ⊥) : U = W := by
      have le : U.comap b.toLinearMap ≤ M := by
        have le' := Submodule.comap_mono (f := b.toLinearMap) sub
        exact le'.trans (Submodule.comap_map_eq_of_injective b.injective M).le
      have good : Stable (action K j) (U.comap b.toLinearMap) := by
        intro g x hx
        change b (action K j g x) ∈ U
        rw [eq]
        exact su g _ hx
      have sur : (U.comap b.toLinearMap).map b.toLinearMap = U :=
        Submodule.map_comap_eq_of_surjective b.surjective U
      have nonzero : U.comap b.toLinearMap ≠ ⊥ := by
        intro e
        rw [e,Submodule.map_bot] at sur
        exact ne sur.symm
      rw [irr _ le good nonzero] at sur
      exact sur.symm
    change b w ∈ twistedDepth j ν S K
    refine Submodule.subset_span ⟨W,⟨w,hw,rfl⟩,stable,simple,
      b v,⟨v,hv,rfl⟩,fun e => nz (b.injective (e.trans (map_zero b).symm)),
      lc.comp_continuous (continuous_id.mul continuous_const),χ,?_⟩
    intro g hg
    rw [← eq,← map_smul,fix g hg]
  exact inc hf

end
end ACSP.ClassSet

