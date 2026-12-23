import ACSP.ThetaCommutatorInput

/-! # Reading the scalar of the commutator on local sections -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {C : FirstSpace k} (P : Coefficients C A) (r s : Map C C)
set_option maxHeartbeats 2200000

theorem Map.ratio_on_sections (e : r.underlying ≫ s.underlying = s.underlying ≫ r.underlying)
    (u : Aˣ) (h : r.HasRatio P s (congrArg Over.Hom.left e) u) :
    scalarCommutator P.projection C.L r.underlying s.underlying e r.lift s.lift u := by
  intro U x
  let eq : r.f ≫ s.f = s.f ≫ r.f := congrArg Over.Hom.left e
  have he : (s.above r eq).app U x =
      (r.above s rfl).app U ((P.multiply u.val).app U x) :=
    congrArg (fun f => Scheme.Modules.Hom.app f U x) h
  rw [P.app] at he
  have hc : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ P.projection.left.appTop).hom u.val =
      P.sections u.val :=
    congrArg (fun g : CommRingCat.of A ⟶ Γ(C.X,⊤) => g.hom u.val) P.on_functions
  change (s.above r eq).app U x = (r.above s rfl).app U
    (C.X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ P.projection.left.appTop).hom u.val) • x)
  rw [hc]
  exact he

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
