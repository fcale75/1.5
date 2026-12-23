import ACSP.HurwitzBinaryDual

/-!
# Change of field for the characters of the level

Every character with values in k factors through evaluation against
the binary characters. Otherwise a linear functional k → F₂ would
detect a nonzero value on the kernel of that evaluation.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Words CubicDescent groupCohomology
noncomputable section
variable {k N : Type} [Field k] [Group N]

section
variable [Algebra F k]

def pullback (k N : Type) [Field k] [Group N] [Algebra F k] :
    (Dual F (Characters N) →ₗ[F] k) →ₗ[k] Space k N where
  toFun l := l.toAddMonoidHom.comp (binaryEval N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem factors (u : Space k N) : (binaryEval N).ker ≤ u.ker := by
  intro n hn
  rw [AddMonoidHom.mem_ker] at hn ⊢
  by_contra ne
  obtain ⟨l,hl⟩ := Projective.exists_dual_ne_zero F ne
  exact hl (LinearMap.congr_fun hn (l.toAddMonoidHom.comp u))

theorem pullback_bijective [FiniteDimensional F (Characters N)] :
    Function.Bijective (pullback k N) := by
  constructor
  · intro l m e
    apply LinearMap.ext
    intro x
    obtain ⟨n,rfl⟩ := eval_onto x
    exact DFunLike.congr_fun e n
  intro u
  let f := (binaryEval N).liftOfSurjective eval_onto ⟨u,factors u⟩
  refine ⟨f.toZModLinearMap 2,?_⟩
  change f.comp (binaryEval N) = u
  exact AddMonoidHom.liftOfRightInverse_comp _ _ _ _

end

theorem character_dimension (k N : Type) [Field k] [CharP k 2] [Group N]
    [FiniteDimensional F (Characters N)] :
    finrank k (Space k N) = finrank F (H1 (Rep.trivial F N F)) := by
  let _ : Algebra F k := (ZMod.castHom (dvd_refl 2) k).toAlgebra
  let b := Module.finBasis F (Dual F (Characters N))
  let u := (b.constr k (M' := k)).trans
    (LinearEquiv.ofBijective (pullback k N) pullback_bijective)
  rw [← u.finrank_eq,finrank_pi,Fintype.card_fin,Subspace.dual_finrank_eq]
  exact (H1IsoOfIsTrivial (Rep.trivial F N F)).toLinearEquiv.finrank_eq.symm

end
end ACSP.Hurwitz.LevelSpace
