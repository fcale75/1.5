import ACSP.EffectiveCurveOrigin

/-! # Gluing maps specified on closed points of open charts of the curve -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {U : Scheme.{0}}
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace CurveMap
open CategoryTheory.Limits Divisor

variable {I : Type} (j g : I → (U ⟶ C.left)) [∀ i, IsOpenImmersion (j i)]
    (σ : Points k → Points k)
    (cov : ∀ x, ∃ i, ∃ y : (Spec (CommRingCat.of k)) ⟶ U, y ≫ j i = Divisor.points c x)
    (over : ∀ i, g i ≫ C.hom = j i ≫ C.hom)
    (act : ∀ i (y : (Spec (CommRingCat.of k)) ⟶ U) x, y ≫ j i = Divisor.points c x → y ≫ g i = Divisor.points c (σ x))

include c cov in
omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem covers (z : C.left) : ∃ i, z ∈ Set.range (j i) := by
  have h : (⊤ : C.left.Opens) ≤ ⨆ i, (j i).opensRange := by
    apply Divisor.open_le c
    intro x _
    obtain ⟨i,y,e⟩ := cov x
    apply Opens.mem_iSup.mpr
    exact ⟨i,origin y,congrArg origin e⟩
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h (show z ∈ (⊤ : C.left.Opens) from trivial))
  exact ⟨i,hi⟩

def cover (cov : ∀ x, ∃ i, ∃ y : (Spec (CommRingCat.of k)) ⟶ U, y ≫ j i = Divisor.points c x) : C.left.OpenCover where
  I₀ := I
  X _ := U
  f := j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨covers c j cov,fun i => inferInstance⟩

include c act over in
omit [CharP k 2] in
theorem agree (i l : I) :
    pullback.fst (j i) (j l) ≫ g i = pullback.snd (j i) (j l) ≫ g l := by
  let a := pullback.fst (j i) (j l)
  let b := pullback.snd (j i) (j l)
  have sq : a ≫ j i = b ≫ j l := pullback.condition
  have : AlgebraicGeometry.IsReduced (pullback (j i) (j l)) := isReduced_of_isOpenImmersion (a ≫ j i)
  have eq : (a ≫ g i) ≫ C.hom = (a ≫ j i) ≫ C.hom := by rw [Category.assoc,over,Category.assoc]
  have : LocallyOfFiniteType ((a ≫ g i) ≫ C.hom) := by rw [eq]; infer_instance
  refine ext_of_apply_eq C.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
  · intro z _ hz
    let t := pointOfClosedPoint ((a ≫ g i) ≫ C.hom) z hz
    let y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C := Over.homMk (t ≫ a ≫ j i) (by
      rw [Category.assoc,← eq]
      exact pointOfClosedPoint_comp _ z hz)
    obtain ⟨x,hx⟩ := c.surjective y
    have e : (t ≫ a) ≫ j i = Divisor.points c x.toAdd := by
      rw [Category.assoc]
      exact congrArg Over.Hom.left hx.symm
    have e' : (t ≫ b) ≫ j l = Divisor.points c x.toAdd := by
      rw [Category.assoc,← sq,← Category.assoc,e]
    have same := (act i _ _ e).trans (act l _ _ e').symm
    have h : t (IsLocalRing.closedPoint k) = z := pointOfClosedPoint_apply _ z hz _
    rw [← h]
    exact congrArg (fun r : (Spec (CommRingCat.of k)) ⟶ C.left => r (IsLocalRing.closedPoint k)) same
  · change (a ≫ g i) ≫ _ = (b ≫ g l) ≫ _
    rw [eq,sq,Category.assoc,Category.assoc,over]

include cov act over in
omit [CharP k 2] in
theorem glue :
    ∃ f : C ⟶ C, ∀ x, c (.ofAdd x) ≫ f = c (.ofAdd (σ x)) := by
  let D := cover c j cov
  let h := agree c j g σ over act
  let F := D.glueMorphisms g h
  have gl (i : I) : j i ≫ F = g i := D.ι_glueMorphisms g h i
  have base : F ≫ C.hom = C.hom := by
    apply D.hom_ext
    intro i
    exact (Category.assoc (j i) F C.hom).symm.trans
      ((congrArg (· ≫ C.hom) (gl i)).trans (over i))
  refine ⟨Over.homMk F base,fun x => ?_⟩
  obtain ⟨i,y,e⟩ := cov x
  ext1
  change Divisor.points c x ≫ F = Divisor.points c (σ x)
  rw [← e,Category.assoc,gl]
  exact act i y x e

end CurveMap
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
