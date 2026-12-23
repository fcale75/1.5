import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Dual
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FinitePush

/-! # Descent of global generation using evaluation on a positive-rank bundle -/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence ModSh
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{0}} {E : X.Mod} {H K : X.Line}

theorem generated_eval (v : E.VB) (nz : ∀ x, Nontrivial (E x))
    (a : (E.dual.twist H).Generated) (b : (E.twist K).Generated) :
    (H * K).GloballyGenerated := by
  have g := (a.tensor b).of_equiv (E.dual.twistTensor E H K)
  rw [dual_eq v.fp] at g
  let ev := (v.fp.eval X.𝒪.self).lift
  refine Generated.globallyGenerated ((g.of_surjective (ev.twist (H*K)) ?_).of_equiv
    (twistSelf (H*K)))
  intro x
  change Function.Surjective (ev x)
  have := (v x).free
  have := nz x
  let B := Module.Free.chooseBasis (X.𝒪 x) (E x)
  let i := Classical.arbitrary (Module.Free.ChooseBasisIndex (X.𝒪 x) (E x))
  intro r
  refine ⟨B.coord i ⊗ₜ[X.𝒪 x] (r • B i), ?_⟩
  change B.coord i (r • B i) = r
  simp

theorem nonzero_push (f : Y ⟶ X) [Surjective f] (x : X) :
    Nontrivial (Y.𝒪.self.fwd f x) := by
  obtain ⟨y,rfl⟩ := f.surjective x
  let s := Y.𝒪.self.isPush_counit f
  let j := s.lift f.map𝒪.toMod
  refine ⟨j (f y) 1,0,?_⟩
  intro e
  have h := s.lift_apply f.map𝒪.toMod y 1
  rw [show s.lift f.map𝒪.toMod (f y) 1 = 0 from e, map_zero] at h
  exact (zero_ne_one : (0 : Y.Os y) ≠ 1) (h.trans (map_one (f.map𝒪 y)))

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.generated_eval
#print axioms ACSP.PicardDual.nonzero_push
