import ACSP.DualIdentification

/-! # Degree assumptions using any model of the dual abelian variety -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
open LocalFrameMap
variable {k J I A C V : Type} [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
    [DecidableEq J] [AddCommGroup A] [AddCommGroup C] [AddCommGroup V]
    {E Z Y L : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y] [GrpObj L]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass c R}
    {w : Omega k} (p : J → (L ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) L p))
    (e : J ≃ I)
set_option maxHeartbeats 3900000
attribute [local instance] RepresentedIndex.b EllipticIndex.ringR EllipticIndex.groupPic

attribute [local instance] PowerDegrees.hom

/-- The dual model has as its geometric points precisely the classes
fixed by all translations. No choice of Tate coordinates is involved. -/
def HasDualDegrees
    (H : EllipticIndex O w (fun i : I => CurveMap.axis p prod (e.symm i)) Z)
    (P : PicardSystem Z.left A) (products : PicardProducts Z) : Prop :=
  ∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (_ : IsProper B.hom)
    (_ : IsReduced B.left) (B₁ B₂ W : Type) (_ : AddCommGroup B₁) (_ : AddCommGroup B₂)
    (_ : AddCommGroup W) (_ : PicardSystem B.left B₁) (_ : PicardSystem (E ⨯ B).left B₂)
    (v : Multiplicative W ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ B))
    (f : W →+ A), Function.Injective f ∧
    (∀ a, a ∈ f.range ↔ ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z,
      P.pullClass P (rightTranslate x).left a = a) ∧ closedDual v f products P.rep ∧
    Nonempty (PowerDegrees p prod e H P f v)

variable {p prod e} {H : EllipticIndex O w (fun i : I => CurveMap.axis p prod (e.symm i)) Z}
    {P : PicardSystem Z.left A} {products : PicardProducts Z}

theorem HasDualDegrees.identify (d : HasDualDegrees p prod e H P products)
    (embed : V →+ A) (inj : Function.Injective embed)
    (image : ∀ a, a ∈ embed.range ↔ ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z,
      P.pullClass P (rightTranslate x).left a = a) :
    ∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (_ : IsProper B.hom)
      (_ : IsReduced B.left) (B₁ B₂ : Type) (_ : AddCommGroup B₁) (_ : AddCommGroup B₂)
      (_ : PicardSystem B.left B₁) (_ : PicardSystem (E ⨯ B).left B₂)
      (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ B)),
      closedDual v embed products P.rep ∧ Nonempty (PowerDegrees p prod e H P embed v) := by
  obtain ⟨B,b,pr,r,B₁,B₂,W,a₁,a₂,w₀,Q,N,v,f,fi,im,cl,⟨laws⟩⟩ := d
  obtain ⟨t,ht⟩ := identify_images embed f inj fi (fun a => (image a).trans (im a).symm)
  exact ⟨B,b,pr,r,B₁,B₂,a₁,a₂,Q,N,_,closedDual.relabel embed f v t ht cl,
    ⟨PowerDegrees.relabel embed t laws ht⟩⟩

end
end ACSP.Inversion.ProjectivePair.Cech
