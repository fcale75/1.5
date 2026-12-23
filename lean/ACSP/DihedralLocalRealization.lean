import ACSP.DihedralLocalMatrix
import ACSP.QuaternionPlaces
import ACSP.UnitaryGram

/-! # Recovering a local isometry from the pairings of its rows -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology Matrix
open scoped Matrix
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "e" => Pi.basisFun D I

theorem rows_of_pairings (r : I → I → D)
    (h : ∀ i j, (H).h (r i) (r j) = (H).h ((e) i) ((e) j)) :
    ∃ g : G, rows g = r := by
  have form (x y : V) : (H).h (evaluate r x) (evaluate r y) = (H).h x y := by
    rw [← (e).sum_repr x,← (e).sum_repr y,map_sum,map_sum]
    simp only [map_smul,evaluate_basis]
    rw [(H).gram_sum ((e).repr x) ((e).repr y) r r,(H).gram_sum ((e).repr x) ((e).repr y) (e) (e)]
    simp only [h]
  have inj : Function.Injective (evaluate r) := by
    intro x y eq
    funext i
    have f := form x ((e) i)
    rw [eq,form,pair_axis,pair_axis] at f
    exact ((d i).isUnit.map (algebraMap K D)).mul_left_inj.mp f.symm
  let : FiniteDimensional K D := B.vector.finiteDimensional
  have sur : Function.Surjective (evaluate r) :=
    (LinearMap.injective_iff_surjective (f := (evaluate r).restrictScalars K)).mp inj
  let u : (H).group := ⟨LinearEquiv.ofBijective (evaluate r) ⟨inj,sur⟩,form⟩
  refine ⟨(model B d).symm u,?_⟩
  funext i
  rw [rows,act,(model B d).apply_symm_apply]
  exact evaluate_basis _ _

end
end ACSP.Arithmetic.LocalIsometry
