import ACSP.HurwitzScaleAway

/-! # Topological automorphism of a local isometry group by a scalar similarity -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
    (b : Dˣ) {s : Kˣ} (norm : b.val * star b.val = algebraMap K D s.val)
local notation "V" => (I → D)
local notation "G" => LocalIsometry B d

def scaleEquiv : (G) ≃* (G) :=
  (model B d).trans ((B.scalarAction d b norm).trans (model B d).symm)

omit [DecidableEq I] in
theorem scale_apply (g : G) (x : V) :
    act (scaleEquiv B d b norm g) x =
      fun i => act g (fun j => x j * b.inv) i * b.val := rfl

omit [DecidableEq I] in
theorem scale_inverse (g : G) (x : V) :
    act ((scaleEquiv B d b norm).symm g) x =
      fun i => act g (fun j => x j * b.val) i * b.inv := rfl

variable [TopologicalSpace D] [IsTopologicalRing D]

def scaleChart : (G) ≃ₜ* (G) where
  toMulEquiv := scaleEquiv B d b norm
  continuous_toFun := by
    apply (inducing B d).continuous_iff.mpr
    apply continuous_pi
    intro x
    change Continuous fun g => act (scaleEquiv B d b norm g) x
    simp only [scale_apply]
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp ((continuous_apply _).comp
      (inducing B d).continuous)).mul continuous_const
  continuous_invFun := by
    apply (inducing B d).continuous_iff.mpr
    apply continuous_pi
    intro x
    change Continuous fun g => act ((scaleEquiv B d b norm).symm g) x
    simp only [scale_inverse]
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp ((continuous_apply _).comp
      (inducing B d).continuous)).mul continuous_const

end
end ACSP.Arithmetic.LocalIsometry
