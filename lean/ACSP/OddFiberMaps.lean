import ACSP.OddTorsionMotions
import ACSP.OddInitialCohomology
import ACSP.CechSquareFirst

/-! # Translated inclusions of the complementary factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 800000

omit [GrpObj Y] in
def sliceAt (x : P) : Y ⟶ X := i ≫ rightTranslate (u (.ofAdd (inc₁ x)))

omit [GrpObj Y] in
theorem slice_zero : sliceAt u inc₁ i 0 = i := by
  rw [sliceAt,map_zero,ofAdd_zero,map_one,translate_one,Category.comp_id]

omit [GrpObj Y] in
theorem slice_move (x a : P) :
    sliceAt u inc₁ i x ≫ rightTranslate (u (.ofAdd (inc₁ a))) = sliceAt u inc₁ i (x+a) := by
  rw [sliceAt,sliceAt,Category.assoc,← translate_mul,← map_mul,← ofAdd_add,map_add inc₁]

variable [IsCommMonObj X] [IsMonHom i]

theorem slice_times (x : P) (j : OddIndex) :
    (sliceAt u inc₁ i x).left ≫ times X j =
    times Y j ≫ (sliceAt u inc₁ i (j.n • x)).left := by
  have e : sliceAt u inc₁ i x ≫ (𝟙 X)^j.n =
      ((𝟙 Y)^j.n) ≫ sliceAt u inc₁ i (j.n • x) := by
    rw [sliceAt,sliceAt,comp_pow,Category.comp_id,rightTranslate,rightTranslate,
      comp_mul,Category.comp_id,← Category.assoc,comp_toBase,mul_pow,
      comp_mul,Category.comp_id,← Category.assoc i,comp_toBase,comp_mul,
      pow_comp,Category.id_comp,← Category.assoc,comp_toBase,
      map_nsmul inc₁,ofAdd_nsmul,map_pow,comp_pow]
  exact congrArg (fun d : Y ⟶ X => d.left) e

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
