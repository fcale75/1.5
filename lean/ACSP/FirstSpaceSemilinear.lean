import ACSP.FirstSpaceScalars

/-! # Semilinearity of pullback follows from the map on global functions -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 900000

namespace FirstSpace
variable {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

namespace Map
variable (u : Map D E) (P : Coefficients D A) (Q : Coefficients E B) (i : A →ₐ[k] B)

def overRing : Prop := ∀ a, u.f.appTop (P.sections a) = Q.sections (i a)

omit [CharP k 2] in
theorem local_over (h : u.overRing P Q i) (U : D.X.Opens) (a : A) :
    u.f.app U (P.localMap U a) = Q.localMap (u.f ⁻¹ᵁ U) (i a) := by
  have e : D.X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ u.f.app U =
      u.f.appTop ≫ E.X.presheaf.map (homOfLE le_top).op :=
    u.f.naturality (homOfLE (show U ≤ ⊤ from le_top)).op
  have r := congrArg (fun g : Γ(D.X,⊤) ⟶ Γ(E.X,u.f ⁻¹ᵁ U) => g.hom (P.sections a)) e
  change u.f.app U (P.localMap U a) =
    E.X.presheaf.map (homOfLE le_top).op (u.f.appTop (P.sections a)) at r
  rw [r,h]
  rfl

omit [CharP k 2] in
theorem commute (h : u.overRing P Q i) (a : A) :
    P.multiply a ≫ u.lift = u.lift ≫ (pushforward u.f).map (Q.multiply (i a)) := by
  ext U x
  change u.lift.app U (P.localMap U a • x) =
    Q.localMap (u.f ⁻¹ᵁ U) (i a) • (show Γ(E.L,u.f ⁻¹ᵁ U) from u.lift.app U x)
  refine (u.lift.app_smul _ x).trans ?_
  rw [← u.local_over P Q i h]
  rfl

theorem pull_pre {q : E.X ⟶ Spec (CommRingCat.of k)} (e : u.f ≫ D.p = q)
    (b : D.L ⟶ D.L) (x : D.H1) :
    pullFirstOver e D.D E.D E.van u.lift (firstMap D.p D.D b x) =
      pullFirstOver e D.D E.D E.van (b ≫ u.lift) x := by
  subst q
  change pullFirst D.p D.D E.D E.van u.lift (firstMap D.p D.D b x) =
    pullFirst D.p D.D E.D E.van (b ≫ u.lift) x
  simp only [pullFirst,LinearMap.comp_apply,firstMap_comp]

theorem semilinear (h : u.overRing P Q i) (a : A) (v : D.H1) :
    u.pull (P.action a v) = Q.action (i a) (u.pull v) := by
  change pullFirstOver u.over D.D E.D E.van u.lift
    (firstMap D.p D.D (P.multiply a) v) =
    firstMap E.p E.D (Q.multiply (i a)) (pullFirstOver u.over D.D E.D E.van u.lift v)
  rw [← pull_post,← u.commute P Q i h]
  exact u.pull_pre _ _ _

end Map
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
