import ACSP.DihedralFirstSequence

/-! # Pullback respects the cohomology sequence over the ground field -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {L M : X.Modules} {f : Y ⟶ X}
    {S : ShortComplex X.Modules} {T : ShortComplex Y.Modules}
variable (hf : f ≫ p = q)

def diagramOfModules (a : S ⟶ T.map (pushforward f)) :
    Diagram f.base (S.map (additiveSheaf X)) (T.map (additiveSheaf Y)) where
  a := forgetLift (M := T.X₁) a.τ₁
  b := forgetLift (M := T.X₂) a.τ₂
  c := forgetLift (M := T.X₃) a.τ₃
  left := by
    have h := congrArg (fun t => (additiveSheaf X).map t) a.comm₁₂.symm
    simp only [Functor.map_comp] at h
    exact h
  right := by
    have h := congrArg (fun t => (additiveSheaf X).map t) a.comm₂₃.symm
    simp only [Functor.map_comp] at h
    exact h

theorem connecting_natural (e : S.ShortExact) (d : T.ShortExact)
    (a : S ⟶ T.map (pushforward f)) (x : Sections p S.X₃ ⊤) :
    induced hf (M := T.X₁) a.τ₁ (connecting p e x) =
      connecting q d (a.τ₃.app ⊤ x) := by
  apply (identify q T.X₁).injective
  rw [induced_apply,connecting_apply]
  refine Eq.trans ?_ (connecting_apply (p := q) d (a.τ₃.app ⊤ x)).symm
  exact natural (diagramOfModules a) (additive_exact e) (additive_exact d) x

theorem coefficient_natural {N P : Y.Modules}
    (u : L ⟶ M) (v : N ⟶ P) (a : L ⟶ (pushforward f).obj N)
    (b : M ⟶ (pushforward f).obj P) (eq : u ≫ b = a ≫ (pushforward f).map v)
    (x : space p L) :
    coefficient q v (induced hf a x) = induced hf b (coefficient p u x) := by
  apply (identify q P).injective
  rw [coefficient_apply,induced_apply,induced_apply,coefficient_apply]
  have h := congrArg (fun t => (additiveSheaf X).map t) eq
  simp only [Functor.map_comp] at h
  exact (pull_square ((additiveSheaf X).map u) ((additiveSheaf Y).map v)
    (forgetLift b) (forgetLift a) h (identify p L x)).symm

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
