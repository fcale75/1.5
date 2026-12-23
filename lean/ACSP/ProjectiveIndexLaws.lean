import ACSP.RiemannRochInputs

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical
variable {k C : Type} [Field k] [CharP k 2] [AddCommGroup C]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C}
set_option maxHeartbeats 3800000

def projectivePowerIndex (O : OriginClass u R) (w : Omega k) : Prop :=
  ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (e : J ≃ I) (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left],
    (∀ f : Y ⟶ Z, IsFinite f.left → Etale f.left → Surjective f.left → Polarization.HasAmple Z) ∧
    (Polarization.HasAmple Z →
    ∃ V : EllipticIndex O w (fun i : I => axis p prod (e.symm i)) Z,
      ∀ (f : Y ⟶ Z) [IsMonHom f], IsFinite f.left → Etale f.left → Surjective f.left →
      ∀ {A : Type} [AddCommGroup A] (P : PicardSystem Z.left A) (S : PicardProducts Z),
        HasDualDegrees p prod e V P S)

def projectiveIndexLaws (O : OriginClass u R) : Prop :=
  ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (e : J ≃ I) (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left],
    (∀ f : Y ⟶ Z, IsFinite f.left → Etale f.left → Surjective f.left → Polarization.HasAmple Z) ∧
    (Polarization.HasAmple Z →
    ∃ V : GeometricIndex O (fun i : I => axis p prod (e.symm i)) Z,
      ∀ (f : Y ⟶ Z) [IsMonHom f], IsFinite f.left → Etale f.left → Surjective f.left →
      ∀ {A : Type} [AddCommGroup A] (P : PicardSystem Z.left A) (S : PicardProducts Z),
        ∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (_ : IsProper B.hom)
          (_ : IsReduced B.left) (B₁ B₂ W : Type) (_ : AddCommGroup B₁) (_ : AddCommGroup B₂)
          (_ : AddCommGroup W) (_ : PicardSystem B.left B₁) (_ : PicardSystem (E ⨯ B).left B₂)
          (v : Multiplicative W ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ B))
          (f : W →+ A), Function.Injective f ∧
          (∀ a, a ∈ f.range ↔ ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z,
            P.pullClass P (rightTranslate x).left a = a) ∧ closedDual v f S P.rep ∧
          Nonempty (GeometricDegrees p prod e V P f v))

variable [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {O : OriginClass u R}

theorem projectiveIndexLaws.rational (h : projectiveIndexLaws O)
    (rank : Module.rank ℤ (curveEnd u) ≤ 4) (w : Omega k)
    (left : O.realizes w.left.endomorphism) (right : O.realizes w.right.endomorphism) :
    projectivePowerIndex O w := by
  intro J I _ _ _ _ Y _ _ _ p _ prod e Z _ _ _
  obtain ⟨give,get⟩ := h p prod e Z
  refine ⟨give,fun amp => ?_⟩
  obtain ⟨V,laws⟩ := get amp
  refine ⟨V.rational w left right rank,?_⟩
  intro f _ fin et sur A _ P S
  obtain ⟨B,g,pr,red,C₁,C₂,W,a,b,c,Q,T,v,i,inj,im,cl,⟨D⟩⟩ := laws f fin et sur P S
  exact ⟨B,g,pr,red,C₁,C₂,W,a,b,c,Q,T,v,i,inj,im,cl,D.rational w left right rank⟩

end
end ACSP.Inversion.ProjectivePair.Cech
