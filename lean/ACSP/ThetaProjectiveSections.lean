import ACSP.ThetaMatrixGroup

/-! # Base change and the weight-one action of the matrix extension -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct Matrix
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
open KernelCoordinates
variable (D : KernelCoordinates φ) {J : Type} [Fintype J] [DecidableEq J]
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)
local notation "sc" => GeneralLinearGroup.scalar J
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

namespace ProjectiveTheta
variable {D} (P : ProjectiveTheta D J)

def pull (f : A →ₐ[k] B) : P.group A →* P.group B where
  toFun x := ⟨(pullPoint φ f x.val.1,GeneralLinearGroup.map f.toRingHom x.val.2),by
    obtain ⟨a,h⟩ := x.property
    refine ⟨Units.map f.toMonoidHom a,?_⟩
    change GeneralLinearGroup.map f.toRingHom x.val.2 = _ * P.value (pullPoint φ f x.val.1)
    rw [h,map_mul,scalar_map,P.value_pull]⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))

theorem pull_scalar (f : A →ₐ[k] B) (a : Aˣ) :
    P.pull f (P.scalar A a) = P.scalar B (Units.map f.toMonoidHom a) :=
  Subtype.ext (Prod.ext (map_one (pullPoint φ f)) (scalar_map f.toRingHom a))

def lift : P.group D.R := ⟨(ThetaScheme.universal D,P.M),by
  refine ⟨1,?_⟩
  change P.M = sc (1 : D.Rˣ) * P.value (D.pointEquivalence D.R (AlgHom.id _ _))
  rw [map_one,_root_.one_mul,P.value_at]
  rfl⟩

def representation (A : Type) [CommRing A] [Algebra k A] : P.group A →* Matrix J J A where
  toFun x := x.val.2.val
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsCommMonObj X] [Nonempty J]

def threeRings : ThetaBaseChange (P.extension D.R) (P.extension R₂) (P.extension R₃) where
  Δ := D.delta
  universal := ThetaScheme.universal D
  line := D.R
  lift _ := P.lift
  over _ := rfl
  pull := P.pull
  points := pullPoint φ
  natural _ _ := rfl
  scalars := P.pull_scalar
  add_points := ThetaScheme.universal_sum D
  commute := Commute.all _ _
  double := P.pull
  direct := P.pull
  comp i j x := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) rfl
    change change i ≫ change j ≫ x.val.1.val = change (i.comp j) ≫ x.val.1.val
    rw [change_comp,Category.assoc]
  scalars' := P.pull_scalar

def sections : P.threeRings.Sections J where
  ρ := P.representation D.R
  σ := P.representation R₂
  pull _ _ := rfl
  scalar a := by
    change Matrix.scalar J a.val = a.val • 1
    rw [Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]

set_option maxHeartbeats 1800000 in
theorem tangent (test : ThetaScheme.MatrixTest D P.M.val) : P.threeRings.TangentTest := by
  let W := P.threeRings
  let pair := W.point P.lift rfl
  refine ⟨D.origin,P.lift,rfl,test pair.pairing ?_⟩
  let E := P.sections
  have sq := congrArg E.σ pair.law
  change E.σ (W.pull includeLeft P.lift * W.pull includeRight P.lift) =
    E.σ ((P.extension (R₂)).scalar pair.pairing *
      (W.pull includeRight P.lift * W.pull includeLeft P.lift)) at sq
  rw [map_mul,map_mul,map_mul,E.scalar,E.pull,E.pull,Matrix.smul_mul,Matrix.one_mul] at sq
  exact sq

end ProjectiveTheta
end
end ACSP.Inversion
