import ACSP.LineRegularAlong
import ACSP.FirstBundleFree

/-! # Regularity along a composite of an inclusion and a map of points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] [AddCommGroup P]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (r : P → X)
    (R : LocalFunctions k P)
set_option maxHeartbeats 1100000

variable {q r R} {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of k)}
    {f : X ⟶ Y}

theorem RegularAlong.comp (h : RegularAlong q r R) (over : f ≫ p = q) :
    RegularAlong p (fun x => f (r x)) R := by
  subst q
  intro x U hx a g hg
  apply h x (f ⁻¹ᵁ U) hx (f.app U a)
  intro y hy
  have eq : f.app U (scalars p U (g y)) = scalars (f ≫ p) (f ⁻¹ᵁ U) (g y) := by
    have t : Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ f.app U =
        f.appTop ≫ X.presheaf.map (homOfLE le_top).op := f.naturality _
    let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
    have s : (b ≫ p.appTop ≫ Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫ f.app U =
        b ≫ (f ≫ p).appTop ≫ X.presheaf.map (homOfLE le_top).op := by
      rw [Category.assoc,Category.assoc,t,Scheme.Hom.comp_appTop,Category.assoc]
    exact congrArg (fun m : CommRingCat.of k ⟶ Γ(X,f ⁻¹ᵁ U) => m.hom (g y)) s
  rw [← eq,← map_sub,← Scheme.preimage_basicOpen]
  exact hg y hy

end
end ACSP.Inversion.ProjectivePair.Cech
