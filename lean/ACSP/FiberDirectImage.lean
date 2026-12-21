import ACSP.CechFiberRestriction
import ACSP.LiftOnDirectImage
import ACSP.ProductOnChart
import ACSP.FiberTranslation
import ACSP.DirectImageProducts

/-! # Restriction of external products from the sheaf on the second factor

At level j take M to be the pullback of the complementary bundle by [j],
and take the direct image of the full bundle by the second projection.
Compare translations at a single rational point of the second factor.
The edge map is constructed using a flasque resolution. The full
level is identified with Čech cohomology on an affine cover. No tensor decomposition or generation is needed. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] {B : QuaternionModel F D} {d : I → Fˣ}

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}



variable {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E' : Evaluation k U W} {s : U →ₗ[k] U} {Q : V.Square}
    {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}


open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair Inversion.ProjectivePair.Cech
variable [CharP k 2] {G : FactorRestriction (A := A) r Q E' s T Y} {j : OddIndex}


structure FiberDirectImage (G : FactorRestriction (A := A) r Q E' s T Y)
    (inc : B₁ →+ X₀) (value : B₁ → Y →ₗ[k] k) (j : OddIndex) where
  X : Scheme.{0}
  p : X ⟶ Spec (CommRingCat.of k)
  [integral : AlgebraicGeometry.IsIntegral X]
  [closed : UniversallyClosed p]
  o : X
  invol : X ⟶ X
  atlas : Atlas X invol o
  M : X.Modules
  total : Scheme.{0}
  π : total ⟶ X
  L : total.Modules
  bundle : LineBundle L
  line : LineBundle M
  frame : BasisAtZero p M atlas
  zeroTotal : total
  involTotal : total ⟶ total
  upstairs : Atlas total involTotal zeroTotal
  localVan : affineAcyclic L
  baseVan : affineAcyclic M
  identify : firstCohomology (π ≫ p) upstairs L ≃ₗ[k] (T.level j).space
  base : V.H →ₗ[k] firstCohomology p atlas M
  limitMap : firstCohomology p atlas M →ₗ[k] W
  base_eq : ∀ z, limitMap (base z) = G.incl.classes z
  multiply : Y → (M ⟶ ((Scheme.Modules.pushforward π).obj L))
  product : Y →ₗ[k] term p ((Scheme.Modules.pushforward π).obj L) atlas {o}
  product_eq : ∀ y, onSections p (multiply y) _ frame.τ = product y
  natural : ∀ z y, includeOne T j (G.prod z y) =
    (identify.toLinearMap.comp (firstEdge p atlas upstairs π L localVan).val)
      (firstMap p atlas (multiply y) (base z))
  chart : LocalFrameMap.FrameOn M (region atlas {o}) frame.τ
  inclusion : B₁ → FiberInclusion π L M
  atZero : ∀ z, limitMap ((inclusion 0).restriction p atlas upstairs baseVan z) =
    G.res.classes (identify z).val
  rigid : ∀ y, rowAtOrigin frame (inclusion 0).eval (product y) = value 0 y
  localProduct : ProductOnChart frame inclusion value j.n product
  points : Set B₁
  span : ∀ x, j.n^2 • x = 0 → x ∈ AddSubgroup.closure points
  lift : ∀ a ∈ points, ∃ (g : (T.level j).T) (t : total ⟶ total)
      (α : L ⟶ (Scheme.Modules.pushforward t).obj L) (over : t ≫ π = π),
    ∃ it : IsIso t, IsIso α ∧
    (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc a ∧
    (letI := it
     ∀ z, (T.level j).ρ g (identify z) =
       identify (thetaOnFirst (π ≫ p) upstairs localVan α (by rw [← Category.assoc,over]) z)) ∧
    ∀ x, t ((inclusion x).i frame.basePoint) = (inclusion (x+a)).i frame.basePoint

attribute [instance] FiberDirectImage.integral FiberDirectImage.closed

namespace FiberDirectImage
variable (C : FiberDirectImage G inc value j)

abbrev edge : firstCohomology C.p C.atlas ((Scheme.Modules.pushforward C.π).obj C.L) →ₗ[k]
    (T.level j).space :=
  C.identify.toLinearMap.comp (firstEdge C.p C.atlas C.upstairs C.π C.L C.localVan).val

theorem injective : Function.Injective C.edge :=
  C.identify.injective.comp (firstEdge C.p C.atlas C.upstairs C.π C.L C.localVan).property

def eval (x : B₁) : (Scheme.Modules.pushforward C.π).obj C.L ⟶ C.M :=
  (C.inclusion x).eval

theorem test (x : B₁) (u : term C.p ((Scheme.Modules.pushforward C.π).obj C.L) C.atlas {C.o}) :
    rowAtOrigin C.frame (C.eval x) u = 0 ↔
      ¬ GeneratesNear C.L ((C.inclusion x).i C.frame.basePoint)
        (U := C.π ⁻¹ᵁ region C.atlas {C.o}) u :=
  (C.inclusion x).test C.frame C.bundle C.chart u

theorem vanish (x : B₁) (y : Y) :
    rowAtOrigin C.frame (C.eval x) (C.product y) = 0 ↔ value (j.n • x) y = 0 := by
  rw [C.test,C.localProduct.support,not_ne_iff]

def restrictAt (x : B₁) : (T.level j).space →ₗ[k] W :=
  C.limitMap.comp (((C.inclusion x).restriction C.p C.atlas C.upstairs C.baseVan).comp
    C.identify.symm.toLinearMap)

theorem restrict_edge (x : B₁) (u) :
    C.restrictAt x (C.edge u) = C.limitMap (firstMap C.p C.atlas (C.eval x) u) := by
  change C.limitMap ((C.inclusion x).restriction C.p C.atlas C.upstairs C.baseVan
    (C.identify.symm (C.identify ((firstEdge C.p C.atlas C.upstairs C.π C.L C.localVan).val u)))) = _
  rw [C.identify.symm_apply_apply,FiberInclusion.restriction_edge]
  rfl

theorem origin (u : (T.level j).space) : C.restrictAt 0 u = G.res.classes u.val := by
  exact (C.atZero (C.identify.symm u)).trans
    (congrArg (fun w : (T.level j).space => G.res.classes w.val) (C.identify.apply_symm_apply u))

theorem restrict_product (x : B₁) (z : V.H) (y : Y) :
    C.restrictAt x (includeOne T j (G.prod z y)) =
      rowAtOrigin C.frame (C.eval x) (C.product y) • G.incl.classes z := by
  rw [C.natural,C.restrict_edge,
    firstMap_value C.frame C.line,C.product_eq,map_smul,C.base_eq]
  rfl

theorem restrict_shift (a : B₁) (ha : a ∈ C.points) :
    ∃ g : (T.level j).T,
      (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc a ∧
      (∀ u, (T.level j).ρ g u ∈ productClasses C.M C.edge ↔ u ∈ productClasses C.M C.edge) ∧
      ∀ x, ∃ b : kˣ, ∀ u ∈ productClasses C.M C.edge,
        C.restrictAt x ((T.level j).ρ g u) = b.val • C.restrictAt (x+a) u := by
  obtain ⟨g,t,α,over,it,ia,hg,geom,moved⟩ := C.lift a ha
  let f := liftOnImage α over
  have act (v) : (T.level j).ρ g (C.edge v) = C.edge (firstMap C.p C.atlas f v) :=
    (geom _).trans (congrArg C.identify
      (firstEdge_equivariant C.upstairs C.p C.atlas C.localVan α over v))
  have ev (x : B₁) (u) :
      rowAtOrigin C.frame (C.eval x) (onSections C.p f _ u) = 0 ↔
      rowAtOrigin C.frame (C.eval (x+a)) u = 0 := by
    rw [C.test,C.test,← moved]
    exact not_congr (liftOnImage_generates α over _ u ((C.inclusion x).i C.frame.basePoint))
  have : IsIso f := by unfold f liftOnImage; infer_instance
  refine ⟨g,hg,productClasses_stable C.edge C.M f _ act,fun x => ?_⟩
  obtain ⟨b,hb⟩ := translated_product C.frame C.line f (C.eval x) (C.eval (x+a)) (ev x)
  refine ⟨b,?_⟩
  rintro _ ⟨μ,z,rfl⟩
  rw [act,C.restrict_edge,C.restrict_edge,hb,map_smul]

end FiberDirectImage
end HamiltonSplit
end
end ACSP.Arithmetic


