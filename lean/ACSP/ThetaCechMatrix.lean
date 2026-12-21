import ACSP.ThetaBundlePoints

/-! # Two base changes suffice for the universal theta matrix

Use the coordinate ring of the kernel for the lift itself, and the
coordinate ring of the square to check its multiplication law. -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] {H : ThetaScheme φ}
    {C : FirstSpace k} {V : Type} [AddCommGroup V] [Module k V] {j : V ≃ₗ[k] C.H1}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

variable (D : KernelCoordinates φ) [IsLocalRing D.R]
local notation "R₂" => D.R ⊗[k] D.R

structure BundleRealization (H : ThetaScheme φ) (j : V ≃ₗ[k] C.H1) where
  single : BaseChange j D.R
  double : BaseChange j (R₂)
  P : H.BundlePoints single
  Q : H.BundlePoints double
  atSingle : ∀ i : D.R →ₐ[k] D.R, P.compatible P i (H.sectionPoint D)
  atDouble : ∀ i : D.R →ₐ[k] R₂, P.compatible Q i (H.sectionPoint D)

namespace BundleRealization
variable {D} (G : BundleRealization D H j) (b : Basis J k V)

def matrix := G.P.matrix b (H.sectionPoint D)

theorem unit : IsUnit (G.matrix b) := (Group.isUnit _).map (G.P.matrix b)

theorem at_point {U : BaseChange j A} (R : H.BundlePoints U)
    (compat : ∀ i : D.R →ₐ[k] A, G.P.compatible R i (H.sectionPoint D))
    (x : base k A ⟶ H.T) :
    H.evaluate D (G.matrix b) x = R.matrix b x := by
  conv_rhs => rw [H.point_eq D x]
  rw [map_mul,R.scalar,Matrix.smul_mul,Matrix.one_mul,
    G.P.specialize R b _ _ (compat _)]
  rfl

theorem law : H.productLaw D (G.matrix b) := by
  unfold productLaw
  rw [G.at_point b G.Q G.atDouble,map_mul,
    G.P.specialize G.Q b _ _ (G.atDouble includeLeft),
    G.P.specialize G.Q b _ _ (G.atDouble includeRight)]
  rfl

theorem test [Nonempty J] [IsCommMonObj X] (center : H.scalarCentreAt (DualNumber k)) :
    MatrixTest D (G.matrix b) :=
  H.matrix_of_centre D _ (G.unit b) (G.law b) center

variable {m : X ⟶ X} (l : H.LiftOver m) (q : Module.End k V)

/-- The first square says that the lift upstairs is the base change
of the given bundle map. The second checks conjugation on the one
universal lift, before taking cohomology. -/
def conjugates : Prop :=
  ∃ (a : FirstSpace.Map C C) (r : G.single.Operator),
    (∀ v, j (q v) = a.pull (j v)) ∧
    FirstSpace.Map.square a G.single.π G.single.π r.m ∧
    FirstSpace.Map.square (G.P.lift (H.sectionPoint D)).m r.m r.m
      (G.P.lift (H.sectionPoint D ≫ l.act)).m

theorem intertwines (h : G.conjugates l q) :
    l.intertwines D (G.matrix b) (LinearMap.toMatrixAlgEquiv b q) := by
  obtain ⟨a,r,real,sq,cov⟩ := h
  have eq : q.baseChange D.R * G.P.action (H.sectionPoint D) =
      G.P.action (H.sectionPoint D ≫ l.act) * q.baseChange D.R :=
    LinearMap.ext (r.intertwine _ _ q a real sq cov)
  have v := congrArg (LinearMap.toMatrixAlgEquiv (b.baseChange D.R)) eq
  rw [map_mul,map_mul,LinearFamily.matrix_baseChange] at v
  unfold LiftOver.intertwines
  rw [G.at_point b G.P G.atSingle]
  exact v

end BundleRealization
end
end ACSP.Inversion.ThetaScheme
