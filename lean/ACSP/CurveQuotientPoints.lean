import ACSP.CurvePowerPoints
import ACSP.GeometricReturn

/-! # Identifying the points of a geometric quotient by its kernel -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y] [GrpObj Z]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (product : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (π₀ : Y ⟶ Z) [IsMonHom π₀]
    (onto : Function.Surjective (onPoints π₀))
    (ker : pointKernel π₀ (CurveMap.labels c p product) = B.subgroup)
    (quot : translationQuotient π₀ (CurveMap.labels c p product) B.subgroup)
set_option maxHeartbeats 2100000
namespace CurveMap
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

include onto ker in
theorem quotient_points :
    ∃ v : Multiplicative X ≃* (pt ⟶ Z), ∀ z : J → Points k,
      labels c p product (.ofAdd z) ≫ π₀ = v (.ofAdd (q.φ z)) := by
  let U := labels c p product
  let f := (onPoints π₀).comp U.toMonoidHom
  have eq (x y : J → Points k) :
      f (.ofAdd x) = f (.ofAdd y) ↔ q.φ x = q.φ y := by
    rw [← div_eq_one,← map_div,← sub_eq_zero (a := q.φ x),← map_sub]
    change (x-y ∈ pointKernel π₀ U) ↔ (x-y ∈ q.φ.ker)
    rw [q.ker]
    exact (congrArg (fun H : AddSubgroup (J → Points k) => x-y ∈ H) ker).to_iff
  choose r hr using q.onto
  let g : Multiplicative X → (pt ⟶ Z) := fun x => f (.ofAdd (r x.toAdd))
  have val (x : J → Points k) : f (.ofAdd x) = g (.ofAdd (q.φ x)) :=
    (eq _ _).mpr (hr _).symm
  have inj : Function.Injective g := by
    intro x y h
    apply Multiplicative.toAdd.injective
    exact (hr _).symm.trans (((eq _ _).mp h).trans (hr _))
  have sur : Function.Surjective g := by
    intro t
    obtain ⟨s,rfl⟩ := onto t
    obtain ⟨z,rfl⟩ := U.surjective s
    exact ⟨.ofAdd (q.φ z.toAdd),(val z.toAdd).symm⟩
  refine ⟨{ Equiv.ofBijective g ⟨inj,sur⟩ with map_mul' := ?_ },val⟩
  intro x y
  change f (.ofAdd (r (x.toAdd + y.toAdd))) = f (.ofAdd (r x.toAdd)) * f (.ofAdd (r y.toAdd))
  rw [← map_mul,← ofAdd_add,eq,hr,map_add,hr,hr]

end CurveMap
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
