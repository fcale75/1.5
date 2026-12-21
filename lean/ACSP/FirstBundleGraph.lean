import ACSP.FirstBundleChange
import ACSP.PrimeSectionProducts

/-! # Recognizing inversion on sections from the zeros of related pairs -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

theorem change_of_graph (R : Submodule k (D.Y × D.Y))
    (total : ∀ y : D.Y, ∃ z, (y,z) ∈ R)
    (vanish : ∀ x y z, (y,z) ∈ R → ((z : D.Y).val x = 0 ↔ (y : D.Y).val (-x) = 0)) :
    ∃ (c : X → kˣ) (h : D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c),
      ∀ y, (y,D.liftNegative h y) ∈ R := by
  let fst := (LinearMap.fst k D.Y D.Y).comp R.subtype
  let snd := (LinearMap.snd k D.Y D.Y).comp R.subtype
  have h (x : X) := equal_vanishing (Y := ↥R) (k := k) ((D.functions.value D.M x).comp snd)
    ((D.functions.value D.M (-x)).comp fst) (fun t : R => vanish x t.val.1 t.val.2 t.property)
  choose c hc using h
  have eq (y z : D.Y) (hz : (y,z) ∈ R) (x : X) : z.val x = (c x).val * y.val (-x) :=
    hc x ⟨(y,z),hz⟩
  have reg := D.regular_of_sections c (fun y => by
    obtain ⟨z,hz⟩ := total y
    exact ⟨z,eq y z hz⟩)
  refine ⟨c,reg,fun y => ?_⟩
  obtain ⟨z,hz⟩ := total y
  have id : z = D.liftNegative reg y := Subtype.ext (funext (eq y z hz))
  rwa [← id]

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
