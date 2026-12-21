import ACSP.ThetaOneMatrix

/-! # Checking equivariance on the universal lift -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y) [IsMonHom φ]
namespace ThetaScheme
variable {φ} (H : ThetaScheme φ)
open KernelCoordinates
variable [IsCommMonObj X] (D : KernelCoordinates φ)
local notation "R" => D.R
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)

variable [IsLocalRing D.R] {J : Type} [Fintype J] [DecidableEq J]
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable {H} {m : X ⟶ X} (l : H.LiftOver m) (M : Matrix J J D.R)

def LiftOver.intertwines (Q : Matrix J J k) : Prop :=
  Q.map (algebraMap k D.R) * M =
    H.evaluate D M (H.sectionPoint D ≫ l.act) * Q.map (algebraMap k D.R)

omit [IsCommMonObj X] [DecidableEq J] in
theorem LiftOver.equivariance (Q : Matrix J J k) (cov : l.intertwines D M Q)
    (x : base k D.R ⟶ H.T) :
    Q.map (algebraMap k D.R) * H.evaluate D M x =
      H.evaluate D M (x ≫ l.act) * Q.map (algebraMap k D.R) := by
  let f := H.coordinate D x
  let a := H.coefficient D x
  have e : x = H.scalar D.R a * H.pull f (H.sectionPoint D) := H.point_eq D x
  have baseQ : (Q.map (algebraMap k D.R)).map f = Q.map (algebraMap k D.R) := by
    ext r s
    exact f.commutes _
  have eq := congrArg (fun t => Matrix.map t f) cov
  rw [Matrix.map_mul,Matrix.map_mul,baseQ,← H.evaluate_natural D M f] at eq
  have act : H.pull f (H.sectionPoint D) ≫ l.act = H.pull f (H.sectionPoint D ≫ l.act) :=
    Category.assoc _ _ _
  rw [e,H.evaluate_at,mul_comp,l.fix,act,H.evaluate_scalar,Matrix.mul_smul,Matrix.smul_mul,eq]

open ProjectivePair.Cech.OddCohomology
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    {O G : Type} [Ring O] [AddCommGroup G]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {ev : O →+* AddMonoid.End G} {f : O → (X ⟶ X)}
    (real : ∀ r, realizes u ev r (f r)) {g : Oˣ}

variable {W : Type} [AddCommGroup W] [Module k W]
open Module

def LiftOver.sectionsAction (unit : IsUnit M) (law : H.productLaw D M)
    (a : H.LiftOver (f g.val)) (b : Basis J k W) (t : Module.End k W)
    (cov : a.intertwines D M (LinearMap.toMatrixAlgEquiv b t)) :
    (H.sectionsOfMatrix D M unit law).SchemeAction (H.threeRings D).Δ g b t where
  u := a.onKernel D real R
  v := a.onKernel D real R₂
  compat i x := (Category.assoc (change i) x a.act).symm
  cov := a.equivariance D M _ cov

end ThetaScheme
end
end ACSP.Inversion
