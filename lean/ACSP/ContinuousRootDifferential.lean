import ACSP.ContinuousRootResolution

/-! # The coinduction differential and the diagonal action on vertices -/
namespace ACSP.Wild
open TopRep CategoryTheory
noncomputable section
variable {W k : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Field k] [TopologicalSpace k] [DiscreteTopology k] (χ : W →* kˣ)

theorem readTerm_translate (n : ℕ) (g : W) (f : Term χ n) (l : List W) :
    readTerm χ n ((resolutionX (rootModule χ) n).ρ g f) (l.map (g * ·)) =
      (χ g : k) * readTerm χ n f l := by
  induction n generalizing l with
  | zero => cases l with
    | nil => rfl
    | cons => simp [readTerm]
  | succ n ih =>
    cases l with
    | nil => simp [readTerm]
    | cons a l =>
      change readTerm χ n ((resolutionX (rootModule χ) n).ρ g (f (g⁻¹ * (g * a))))
        (l.map (g * ·)) = _
      rw [inv_mul_cancel_left,ih]
      rfl

theorem readTerm_invariant (n : ℕ) (f : Term χ n) :
    f ∈ (resolutionX (rootModule χ) n).ρ.invariants ↔ Equivariant χ (readTerm χ n f) := by
  constructor
  · intro h g l
    have e := readTerm_translate χ n g f l
    rwa [h g] at e
  · intro h g
    apply readTerm_injective
    funext l
    have e := readTerm_translate χ n g f (l.map (g⁻¹ * ·))
    rw [← h] at e
    simpa [List.map_map,Function.comp_def] using e

omit [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [TopologicalSpace k] [DiscreteTopology k] in
theorem d_empty_support (f : List W → k) (h : ∀ l, f l = 0) (l : List W) :
    d f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [d,h,ih (front a f) (fun s => h (a :: s)),sub_zero]

theorem readTerm_d (n : ℕ) (f : Term χ n) :
    readTerm χ (n+1) ((TopRep.d (rootModule χ) n).hom f) = d (readTerm χ n f) := by
  funext l
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [d,d_empty_support (front a (readTerm χ 0 f)) (fun _ => rfl),sub_zero]
      rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      change readTerm χ (n+1) (f - (TopRep.d (rootModule χ) n).hom (f a)) l = _
      rw [readTerm_sub,Pi.sub_apply,ih,d]
      rfl

end
end ACSP.Wild

