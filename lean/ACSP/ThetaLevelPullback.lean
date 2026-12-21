import ACSP.ThetaFirstPullback
import ACSP.ThetaCohomologyLevel

/-! # Pullbacks between the representations at two odd levels

The graph specifies which lifts are compatible at the level of
bundles. The only comparison in the ambient vector space says that
the given map realizes the pullback without any translates. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X Y : Scheme.{0}} {t : X ⟶ X} {u : Y ⟶ Y} {f : Y ⟶ X}
    (square : u ≫ f = f ≫ t) {N : Y.Modules} {R : ShortComplex Y.Modules}

set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharP k 2] {p : X ⟶ Spec (CommRingCat.of k)}
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y} (D : Atlas X s o) (E : Atlas Y v w)
    {L : X.Modules} (vanL : affineAcyclic L) (vanN : affineAcyclic N)
    (a : L ⟶ (Scheme.Modules.pushforward f).obj N)

variable {q : Y ⟶ Spec (CommRingCat.of k)}

def pullFirstOver (hf : f ≫ p = q) (D : Atlas X s o) (E : Atlas Y v w)
    (vanN : affineAcyclic N) (a : L ⟶ (Scheme.Modules.pushforward f).obj N) :
    firstCohomology p D L →ₗ[k] firstCohomology q E N := by
  subst q
  exact pullFirst p D E vanN a

namespace ThetaLinearization
variable (hf : f ≫ p = q)
variable {T K U J : Type} [Group T] [Group K] [Group U] [Group J]
    {C : ThetaExtension k T K} {C' : ThetaExtension k U J}
    (A : ThetaLinearization p L C) (B : ThetaLinearization q N C')

theorem operator_pull (g : T) (h : U)
    (sq : B.translate h ≫ f = f ≫ A.translate g)
    (comm : A.lift g ≫ (Scheme.Modules.pushforward (A.translate g)).map a =
      a ≫ pushLift sq (B.lift h))
    (x : firstCohomology p D L) :
    pullFirstOver hf D E vanN a (A.operator D vanL g x) =
      B.operator E vanN h (pullFirstOver hf D E vanN a x) := by
  subst q
  let _ := A.iso g
  let _ := B.iso h
  exact pullFirst_equivariant sq D E vanL vanN a (A.lift g) (B.lift h)
    (A.over g) (B.over h) comm x

variable {Z : Type} [AddCommGroup Z] [Module k Z] {W W' : Submodule k Z}
    (i : firstCohomology p D L ≃ₗ[k] W) (j : firstCohomology q E N ≃ₗ[k] W')
    {S : C.Symmetry} {S' : C'.Symmetry}

def levelPull (P : ThetaExtension.Symmetry.Pullback S S')
    (lifts : ∀ g h, (g,h) ∈ P.graph → ∃ sq : B.translate h ≫ f = f ≫ A.translate g,
      A.lift g ≫ (Scheme.Modules.pushforward (A.translate g)).map a =
        a ≫ pushLift sq (B.lift h))
    (φ : Z →ₗ[k] Z)
    (realize : ∀ x, φ (i x).val = (j (pullFirstOver hf D E vanN a x)).val) :
    (A.level D vanL i S).Pull (B.level E vanN j S') φ := by
  have maps : ∀ z ∈ W, φ z ∈ W' := by
    intro z hz
    obtain ⟨x,hx⟩ := i.surjective ⟨z,hz⟩
    have e : (i x).val = z := congrArg Subtype.val hx
    rw [← e,realize]
    exact Subtype.property _
  refine ⟨P,maps,?_⟩
  intro g h pair z
  obtain ⟨sq,comm⟩ := lifts g h pair
  obtain ⟨x,rfl⟩ := i.surjective z
  have eq : (⟨φ (i x).val,maps _ (i x).property⟩ : W') =
      j (pullFirstOver hf D E vanN a x) := Subtype.ext (realize x)
  change φ ((A.level D vanL i S).ρ g (i x)).val =
    ((B.level E vanN j S').ρ h ⟨φ (i x).val,maps _ (i x).property⟩).val
  erw [A.level_action D vanL i S g x,realize,eq,B.level_action E vanN j S' h,
    operator_pull D E vanL vanN a hf A B g h sq comm]

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

