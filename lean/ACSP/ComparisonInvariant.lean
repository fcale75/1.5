import ACSP.ComparisonHorizontal

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace ProjectivePair.Cech.LocalFrameMap
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme ComparisonPairing
noncomputable section
set_option maxHeartbeats 4800000
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y W V : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : locallyFreeOne C.L) (t : Lift C D line)
    {H : (C.overSpace ⨯ Y).left.Modules} {M : C.X.Modules}
    (T : Family φ C.L H M) (l : locallyFreeOne H) (m : locallyFreeOne M)
local notation "G" => C.overSpace

variable [IsCommMonObj C.overSpace] [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
local notation "U" => base k (DualNumber k)
local notation "π" => (prod.fst : U ⨯ G ⟶ U)
local notation "ρ" => (prod.snd : U ⨯ G ⟶ G)

include T l m in
/-- Commutation of the lifts makes the comparison invariant on the
whole fiber square, not just on geometric points. -/
theorem comparison_invariant {x : D.R →ₐ[k] DualNumber k}
    (central : centralTangent C D line t x) :
    D.invariantComparison H (change x ≫ D.inclusionMap) := by
  obtain ⟨j,hj⟩ := horizontal_comparison C D line t T l m (change x)
  refine ⟨j,?_⟩
  intro W p q s pq qs e f
  let d := p ≫ π
  let z := p ≫ ρ
  let z' := q ≫ ρ
  let w := (d ≫ change x) ≫ D.inclusionMap
  let a := w * z
  let b := w * z'
  let u := p ≫ slicePoint φ (change x ≫ D.inclusionMap)
  let v := p ≫ slicePoint φ (1 : U ⟶ G)
  have eq : z * (s ≫ D.inclusionMap) = z' := qs.symm
  have hu : prod.lift w (z ≫ φ) = u := by
    unfold u
    rw [← slice_lift C,prod.comp_lift,← Category.assoc p π,← Category.assoc p ρ]
    unfold w d z
    simp only [Category.assoc]
  have hv : prod.lift (1 : W ⟶ G) (z ≫ φ) = v := by
    unfold v
    rw [← slice_lift C,prod.comp_lift,← Category.assoc p ρ,comp_one,comp_one]
  have ez : z * w = a := _root_.mul_comm _ _
  have ez' : z' * w = b := _root_.mul_comm _ _
  have ab : a * (s ≫ D.inclusionMap) = b := by
    unfold a b
    rw [_root_.mul_assoc,eq]
  have hp := hj p d z w a u v rfl rfl rfl rfl rfl hu hv rfl ez
  have hq := hj q d z' w b u v pq rfl rfl e f
    (translated_first C D eq hu) (translated_first C D eq hv) rfl ez'
  obtain ⟨i,hi⟩ := translation_independent C D line t T l m eq
  have top := hi w a b u hu rfl rfl ab
  have bot := hi 1 z z' v hv (_root_.one_mul z) (_root_.one_mul z') eq
  have comm := tangent_parallelogram C D line t z s a central d z' b ez eq ab ez'
  exact (TensorPairing.Respects.square top bot hq hp comm (pullback_line_class z'.left m)).symm

end
end ACSP.Inversion.UniversalShift
