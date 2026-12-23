import ACSP.IntrinsicPowerRR

/-! # The index theorem on a single abelian variety

The geometric inputs below do not mention endomorphism matrices,
a prescribed isogeny, elliptic curves or any choice of quotient.
The degree is extended by zero to non-isogenies in equal dimensions.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

structure AbelianInvariants (k : Type) [Field k] where
  dim : Over (Spec (CommRingCat.of k)) → ℕ
  degree : ∀ {X Y : Over (Spec (CommRingCat.of k))}, (X ⟶ Y) → ℕ
  ample : ∀ {X : Over (Spec (CommRingCat.of k))}, X.left.Modules → Prop
  principal : ∀ {X : Over (Spec (CommRingCat.of k))}, X.left.Modules → Prop

variable {k : Type} [Field k] (D : AbelianInvariants k)
    (X Y : Over (Spec (CommRingCat.of k))) [GrpObj X] [GrpObj Y]

structure AbelianIndexLaw (D : AbelianInvariants k)
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : Prop where
  finite : lineFinite X
  principal_ample : ∀ L : X.left.Modules, D.principal (X := X) L → D.ample (X := X) L
  powers : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (a : A),
    D.ample (X := X) (P.rep a) → ∀ m : ℕ, 0 < m → D.ample (X := X) (P.rep (m • a))
  polynomial : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    D.ample (X := X) (P.rep h) → ∀ a : A, ∃ p : Polynomial ℝ, ∀ n : ℕ,
      p.eval (n:ℝ) = (coherentEuler X.hom (D.dim X) (P.rep (n • h + a)) : ℝ)
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    D.ample (X := X) (P.rep h) → ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (coherentEuler X.hom (D.dim X) (P.rep (n • h + a)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    D.principal (X := X) (P.rep h) → Nonempty (PrincipalRR P h D.degree (D.dim X))

/-- Finite étale covers preserve dimension and detect ampleness.
The Euler characteristic scales by the degree. -/
structure AbelianCoverLaw (D : AbelianInvariants k)
    (X Y : Over (Spec (CommRingCat.of k))) (f : X ⟶ Y) : Prop where
  dimension : D.dim X = D.dim Y
  positive : 0 < D.degree f
  ample : ∀ L : Y.left.Modules, locallyFreeOne L → ∀ M : X.left.Modules,
    Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ M) →
    D.ample (X := X) M → D.ample (X := Y) L
  scale : ∀ L : Y.left.Modules, locallyFreeOne L →
    coherentEuler X.hom (D.dim X) ((Scheme.Modules.pullback f.left).obj L) =
      (D.degree f : ℤ) * coherentEuler Y.hom (D.dim Y) L

end
end ACSP.Inversion.ProjectivePair.Cech
