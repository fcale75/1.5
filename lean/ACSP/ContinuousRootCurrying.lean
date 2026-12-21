import ACSP.ContinuousRootResolution

/-! # Continuous families of homogeneous cochains and iterated continuous maps -/
namespace ACSP.Wild
open TopRep CategoryTheory
noncomputable section
variable {W k : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Field k] [TopologicalSpace k] [DiscreteTopology k] (χ : W →* kˣ)

theorem readTerm_continuous [LocallyCompactSpace W] (n : ℕ) {X : Type}
    [TopologicalSpace X] (f : C(X, Term χ n)) (L : List (X → W))
    (h : ∀ l ∈ L, Continuous l) :
    Continuous (fun x => readTerm χ n (f x) (evaluate L x)) := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => exact f.continuous
    | cons => exact continuous_const
  | succ n ih =>
    cases L with
    | nil => exact continuous_const
    | cons a L =>
      let g : C(X, C(W, Term χ n)) := f
      exact ih ⟨fun x => g x (a x),g.continuous.eval (h _ List.mem_cons_self)⟩ L
        (fun l hl => h _ (List.mem_cons_of_mem _ hl))

theorem readTerm_smooth [LocallyCompactSpace W] (n : ℕ) (f : Term χ n) :
    Smooth (readTerm χ n f) := by
  intro X _ L h
  exact (IsLocallyConstant.iff_continuous _).mpr
    (readTerm_continuous χ n (ContinuousMap.const X f) L h)

theorem curry_family (n : ℕ) {X : Type} [TopologicalSpace X] (b : X → List W → k)
    (len : ∀ x l, l.length ≠ n → b x l = 0)
    (sm : ∀ (Y : Type) [TopologicalSpace Y] (u : C(Y,X)) (L : List (Y → W)),
      (∀ l ∈ L, Continuous l) → Continuous (fun y => b (u y) (evaluate L y))) :
    ∃ f : C(X, Term χ n), ∀ x, readTerm χ n (f x) = b x := by
  induction n generalizing X with
  | zero =>
    refine ⟨⟨fun x => b x [],sm X (ContinuousMap.id X) [] (by simp)⟩,?_⟩
    intro x
    funext l
    cases l with
    | nil => rfl
    | cons a l => exact (len x _ (by simp)).symm
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (X := X × W) (fun z l => b z.1 (z.2 :: l))
      (fun z l h => len _ _ (by simpa using h)) (by
        intro Y _ u L h
        refine sm Y ⟨_,u.continuous.fst⟩ ((fun y => (u y).2) :: L) ?_
        intro l hl
        rcases List.mem_cons.mp hl with rfl|hl
        · exact u.continuous.snd
        exact h l hl)
    refine ⟨f.curry,?_⟩
    intro x
    funext l
    cases l with
    | nil => exact (len x [] (by simp)).symm
    | cons a l => exact congrFun (hf (x,a)) l

theorem curry_term (n : ℕ) (b : List W → k)
    (len : ∀ l, l.length ≠ n → b l = 0) (sm : Smooth b) :
    ∃ f : Term χ n, readTerm χ n f = b := by
  obtain ⟨f,hf⟩ := curry_family χ n (X := Unit) (fun _ => b) (fun _ => len)
    (fun Y _ _ L h => (sm Y L h).continuous)
  exact ⟨f (),hf ()⟩

end
end ACSP.Wild

