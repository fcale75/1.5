import ACSP.DepthScaleMultiplier

/-! # Conjugation in symplectic coordinates at a split place -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
    (b : Dˣ) {s : Kˣ} (norm : b.val * star b.val = algebraMap K D s.val)
local notation "V" => (I → D)
local notation "G" => LocalIsometry B d
open Sp SplitUnitary Matrix
variable (δ : D ≃ₐ[K] Two K) (adj : ∀ x, δ (star x) = adjugate (δ x))
local notation "R" => B.standardRows d δ adj
local notation "S" => splitEquiv B d δ adj
local notation "T" => rightScale (I := I) b

def symplecticScale : Vec I K ≃ₗ[K] Vec I K := (R).rowEquiv (T)

include norm in
theorem symplectic_multiplier (x y : Vec I K) :
    form (symplecticScale B d b δ adj x) (symplecticScale B d b δ adj y) =
      s.val * form x y :=
  (R).row_multiplier (T) s.val (δ.commutes _) (B.right_similarity d b norm) x y

theorem scale_intertwines (g : G) (x : Vec I K) :
    symplecticScale B d b δ adj (Sp.act ((S).symm g) x) =
      Sp.act ((S).symm (scaleEquiv B d b norm g)) (symplecticScale B d b δ adj x) := by
  apply (R).intertwines_rows (T)
  intro y
  have e (z : G) : (R).equiv ((S).symm z) = model B d z :=
    (R).equiv.apply_symm_apply _
  rw [e,e]
  exact B.scalar_act d b norm (model B d g) y

end
end ACSP.Arithmetic.LocalIsometry
