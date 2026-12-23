import ACSP.AmplePowerCohomology

namespace ACSP.Polarization
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k J A B : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
set_option maxHeartbeats 2600000
open PicardSystem
variable {R : PicardSystem E.left B} (O : OriginClass c R)
    (Q : PicardSystem P.left A) (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
variable {C : Type} [AddCommGroup C] {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {M : PicardSystem Z.left C} {S : PicardProducts Z}
    (L : DualVariety M S)
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW
variable [IsAlgClosed k] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    (pol : (invariants k).principal (X := P) (Q.rep (powerOrigin O Q p)))
    (dim : numericalDimension P = numericalDimension Z)

variable [CharP k 2] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    {U : PicardProducts P} (D : DualVariety Q U)
    (laws : AmpleInputs k) (symm : R.pullClass R (inverseMap E) O.base = O.base)

include pol dim D laws symm in
theorem ample_degree_from_axes [IsCommMonObj P]
    (dil : Snapper.dilation P)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 P)^n : P ⟶ P).left)
    (f : P ⟶ Z) [IsMonHom f]
    (fin : IsFinite f.left) (et : Etale f.left) (sur : Surjective f.left)
    (g : L.B ⟶ P)
    (axis_eq : ∀ i w, M.pullClass R (CurveMap.axis p prod i ≫ f).left (L.incl w) =
      O.delta (c.symm (L.points (.ofAdd w) ≫ g ≫ p i)).toAdd) :
    degree g.left = degree f.left := by
  obtain ⟨u,_,du,apply_u⟩ := D.normalize _ pol (L.dimension.trans dim.symm) (D.dual L f)
  obtain ⟨a,_,_,amp,_⟩ := reverse_ample Q M U _ pol.1
    (powerOrigin_symmetric O Q p symm) finite f
  have cx := laws.principal Q _ pol dil
  have cy := laws.quotient D cx f _ pol (powerOrigin_symmetric O Q p symm) finite ⟨_,amp⟩
  have deg := du.trans (D.etale_degree L cx cy _ pol
    (powerOrigin_symmetric O Q p symm) f (D.etale_scale L cx cy
      _ pol (powerOrigin_symmetric O Q p symm) finite f))
  have act (w : L.W) : M.pullClass Q f.left (L.incl w) =
      Q.pullClass Q (rightTranslate (L.points (.ofAdd w) ≫ u)).left (powerOrigin O Q p)
        - powerOrigin O Q p := by
    rw [apply_u,D.dual_eval,L.cl_point]
  suffices g = u from this.symm ▸ deg
  apply proper_ext
  intro z
  obtain ⟨w,rfl⟩ := L.points.surjective z
  change L.points (.ofAdd w.toAdd) ≫ g = L.points (.ofAdd w.toAdd) ≫ u
  obtain ⟨x,hx⟩ := (labels c p prod).surjective (L.points (.ofAdd w.toAdd) ≫ u)
  rw [← hx]
  apply Fan.IsLimit.hom_ext prod
  intro i
  have h := axis_eq i w.toAdd
  rw [Over.comp_left,M.pull_comp Q R,act,← hx] at h
  have eq := O.injective ((powerOrigin_axis O Q p prod x.toAdd i).symm.trans h)
  change (L.points (.ofAdd w.toAdd) ≫ g) ≫ p i = tuple c p prod x ≫ p i
  rw [Category.assoc,coordinate,eq]
  exact (c.apply_symm_apply _).symm


end
end ACSP.Polarization
