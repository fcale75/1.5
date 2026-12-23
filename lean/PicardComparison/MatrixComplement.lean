import RankComplement
import ACSP.CurveAxesMatrix
import ACSP.RealizeCurveMatrix
import EulerSelfMap

/-! # Every isogeny of the elliptic power has a complementary isogeny

The action on geometric points determines the matrix. Surjectivity
gives right cancellation and finite rank clears the denominator.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Arithmetic.HamiltonSplit TateQuotient CurveMap
open Inversion HamiltonCurve Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
variable {k J : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Fintype J] [DecidableEq J]
    {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (p : J → (X ⟶ E)) [∀ j, IsMonHom (p j)]
    (lim : IsLimit (Fan.mk (f := fun _ : J => E) X p))

local notation "ρ" => realizeMatrix u p lim (Equiv.refl J)

theorem matrix_faithful : Function.Injective (ρ) := by
  intro a b eq
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  have h := realizeMatrix_apply u p lim (Equiv.refl J) a (Pi.single j x)
  rw [eq,realizeMatrix_apply] at h
  have e := congrFun (Multiplicative.ofAdd.injective ((labels u p lim).injective h)) i
  rw [matrix_single,matrix_single] at e
  exact e.symm

theorem matrix_times (n : ℕ) : ρ (n • (1 : Matrix J J (curveEnd u))) = (𝟙 X)^n := by
  apply proper_ext
  intro z
  obtain ⟨x,rfl⟩ := (labels u p lim).surjective z
  change labels u p lim (.ofAdd x.toAdd) ≫ _ = _
  rw [realizeMatrix_apply,comp_pow,Category.comp_id,← map_pow]
  apply congrArg (labels u p lim)
  rw [← show (Multiplicative.ofAdd (n • x.toAdd)) = x^n from ofAdd_nsmul _ _]
  apply congrArg Multiplicative.ofAdd
  change matrixOnPoints (n • (1 : Matrix J J (curveEnd u))) x.toAdd = n • x.toAdd
  funext i
  change (∑ j, pointEval u (x.toAdd j) (n • ((1 : Matrix J J (curveEnd u)) i j))) = _
  simp only [map_nsmul,← Finset.smul_sum]
  exact congrArg (n • ·) (congrFun (matrix_identity (c := u) x.toAdd) i)

include lim in
theorem power_complements (rank : Module.rank ℤ (curveEnd u) ≤ 4) : hasComplements X := by
  intro f hf fin
  let a := axisMatrix u p lim (Equiv.refl J) f
  have eq : f = ρ a :=
    realizeMatrix_unique u p lim (Equiv.refl J) a f (axisMatrix_action u p lim (Equiv.refl J) f)
  have := FiniteDegree.onto rfl f
  have inj : Function.Injective (fun b => b * a) := by
    intro b c e
    have w := congrArg (ρ) e
    rw [realizeMatrix_mul,realizeMatrix_mul,← eq] at w
    apply matrix_faithful u p lim
    apply proper_ext
    intro z
    obtain ⟨t,rfl⟩ := lift_proper_point f z
    rw [Category.assoc,Category.assoc,w]
  obtain ⟨b,n,hn,ba,ab⟩ := complement_in_ring (matrix_finite_rank rank) a inj
  refine ⟨ρ b,inferInstance,n,hn,?_,?_⟩
  · rw [eq,← realizeMatrix_mul,ab,matrix_times]
  · rw [eq,← realizeMatrix_mul,ba,matrix_times]

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.power_complements
