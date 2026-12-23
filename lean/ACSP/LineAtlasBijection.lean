import ACSP.LineAtlasProduct

/-! # Testing a map on the trivializing opens of a cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas

theorem bijective (cov : Covers W)
    (f : ∀ V : X.Opens, V ≤ U → Γ(M,V) → Γ(L,V))
    (nat : ∀ V h T (a : T ≤ V) x, LocalFrameMap.res L a (f V h x) =
      f T (a.trans h) (LocalFrameMap.res M a x))
    (bij : ∀ (i : ι) (V : X.Opens) (h : V ≤ U), V ≤ W i → Function.Bijective (f V h)) :
    Function.Bijective (f U le_rfl) := by
  constructor
  · intro x y e
    apply LineAtlas.ext cov
    intro i V h a
    apply (bij i V h a).1
    exact (nat U le_rfl V h x).symm.trans
      ((congrArg (LocalFrameMap.res L h) e).trans (nat U le_rfl V h y))
  intro z
  have lift (i : ι) (V : X.Opens) (h : V ≤ U) (a : V ≤ W i) :
      ∃ x, f V h x = LocalFrameMap.res L h z := (bij i V h a).2 _
  choose t ht using lift
  have eq (i j : ι) (V : X.Opens) (h : V ≤ U) (a : V ≤ W i) (b : V ≤ W j) :
      t i V h a = t j V h b :=
    (bij i V h a).1 ((ht i V h a).trans (ht j V h b).symm)
  have rest (i : ι) (V : X.Opens) (h : V ≤ U) (a : V ≤ W i) (T : X.Opens) (b : T ≤ V) :
      LocalFrameMap.res M b (t i V h a) = t i T (b.trans h) (b.trans a) := by
    apply (bij i T (b.trans h) (b.trans a)).1
    rw [← nat V h T b,ht,ht,restrict_twice]
  obtain ⟨x,hx⟩ := assemble cov t eq rest
  refine ⟨x,LineAtlas.ext cov ?_⟩
  intro i V h a
  rw [nat,hx i V h a,ht]

variable (A : LineAtlas M W) (B : LineAtlas N W) (C : LineAtlas L W)
    (p : Multiply A B C) (cov : Covers W)

theorem frame_bijective {i : ι} (a : V ≤ W i) {y : Γ(N,V)} (hy : LocalFrameMap.FrameOn N V y) :
    Function.Bijective (fun x => localProduct A B C a x y) := by
  have g : Function.Bijective (fun r : Γ(X,V) => r • y) := by
    have e := hy V le_rfl
    rw [restrict_id] at e
    exact e
  have e : (fun x => localProduct A B C a x y) =
      (C.coord a).symm ∘ B.coord a ∘ (fun r : Γ(X,V) => r • y) ∘ A.coord a := by
    funext x
    simp only [Function.comp_apply]
    rw [map_smul (B.coord a)]
    rfl
  rw [e]
  exact (C.coord a).symm.bijective.comp
    ((B.coord a).bijective.comp (g.comp (A.coord a).bijective))

include p cov in
theorem mul_bijective {y : Γ(N,U)} (hy : LocalFrameMap.FrameOn N U y) :
    Function.Bijective (fun x => mul A B C cov p x y) := by
  have h := bijective (M := M) (L := L) (U := U) cov
    (fun _ h x => mul A B C cov p x (LocalFrameMap.res N h y))
    (by
      intro V h T b x
      rw [← mul_res,restrict_twice])
    (by
      intro i V h a
      have e (x : Γ(M,V)) : mul A B C cov p x (LocalFrameMap.res N h y) =
          localProduct A B C a x (LocalFrameMap.res N h y) := by
        have t := mul_eq A B C p cov x (LocalFrameMap.res N h y) le_rfl a
        rw [restrict_id,restrict_id,restrict_id] at t
        exact t
      simp only [e]
      exact frame_bijective A B C a (PointFrames.frame_restrict hy h))
  rw [restrict_id] at h
  exact h

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech
