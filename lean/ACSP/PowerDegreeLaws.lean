import ACSP.PolarComposite
import ACSP.EllipticIndex
import ACSP.CoverDegreeDescent

/-! # Degree laws on an elliptic power, its quotient and the dual

Only the degree of the dual of a finite étale quotient is needed.
Restriction to each elliptic axis characterizes this dual map.
No compatibility of polarizations on different varieties is included. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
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

structure PowerDegrees
    (H : EllipticIndex O w (fun i : I => CurveMap.axis p prod (e.symm i)) Z)
    (P : PicardSystem Z.left A) (embed : V →+ A)
    (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)) where
  degree : (Z ⟶ Y) → ℕ
  length : degreeByKernel degree
  middle : (L ⟶ Y) → ℕ
  power : (L ⟶ L) → ℕ
  back : (Y ⟶ L) → ℕ
  pre : ∀ f : L ⟶ Z, IsMonHom f → ∀ g : Z ⟶ Y, IsMonHom g →
    middle (f ≫ g) = H.index.euler.degree f * degree g
  post : ∀ f : L ⟶ Y, IsMonHom f → ∀ g : Y ⟶ L, IsMonHom g →
    power (f ≫ g) = middle f * back g
  dual_degree : ∀ f : L ⟶ Z, IsMonHom f → IsFinite f.left → Etale f.left →
    Surjective f.left → ∀ g : Y ⟶ L, IsMonHom g →
    (∀ i y, P.pullClass R (CurveMap.axis p prod i ≫ f).left (embed y) =
      O.delta (c.symm (v (.ofAdd y) ≫ g ≫ p i)).toAdd) → back g = H.index.euler.degree f
  endo : H.R → (L ⟶ L)
  [hom : ∀ r, IsMonHom (endo r)]
  entries : ∀ r, actsBy c p prod w (endo r) ((H.ρ r).submatrix e e)
  agree : ∀ r, power (endo r) = H.data.δ r

attribute [local instance] PowerDegrees.hom
variable {p prod e} {H : EllipticIndex O w (fun i : I => CurveMap.axis p prod (e.symm i)) Z}
    {P : PicardSystem Z.left A} {embed : V →+ A}
    {v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    (D : PowerDegrees p prod e H P embed v)
    {d : V →+ (J → Points k)} {π₀ : L ⟶ Z} [IsMonHom π₀]
    (restrict : ∀ i y, P.pullClass R (CurveMap.axis p prod i ≫ π₀).left (embed y) =
      O.delta (d y i))
    {g : Y ⟶ L} [IsMonHom g]
    (dual : ∀ y, v (.ofAdd y) ≫ g = labels c p prod (.ofAdd (d y)))

include restrict dual in
theorem PowerDegrees.degree_dual
    (cover : IsFinite π₀.left ∧ Etale π₀.left ∧ Surjective π₀.left) :
    D.back g = H.index.euler.degree π₀ := by
  apply D.dual_degree π₀ (by infer_instance) cover.1 cover.2.1 cover.2.2 g (by infer_instance)
  intro i y
  rw [restrict,← Category.assoc,dual]
  change _ = O.delta (c.symm (tuple c p prod (.ofAdd (d y)) ≫ p i)).toAdd
  rw [coordinate,c.symm_apply_apply]
  rfl

variable [Fintype J] [IsProper L.hom] [IsReduced L.left] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X : Type} [AddCommGroup X]
    {u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}

include restrict dual in
theorem PowerDegrees.adjoint (a : A) {δ : X →+ V}
    (tr : ∀ x, P.pullClass P (rightTranslate (u (.ofAdd x))).left a - a = embed (δ x))
    (f : Z ⟶ Y) [IsMonHom f] (act : ∀ x, u (.ofAdd x) ≫ f = v (.ofAdd (δ x))) :
    D.endo (H.data.polar (P.pullClass H.index.power π₀.left a)) = π₀ ≫ f ≫ g := by
  apply (D.entries _).unique
  refine polarMatrix.composite (P := P) (Q := H.index.power) (a := a) (O := O) (u := u)
    (v := v) (π₀ := π₀) (embed := embed) ?_ restrict tr f act g dual
  intro i j
  simpa only [Equiv.symm_apply_apply,Matrix.submatrix_apply] using
    H.entries (P.pullClass H.index.power π₀.left a) (e i) (e j)

end
end ACSP.Inversion.ProjectivePair.Cech
