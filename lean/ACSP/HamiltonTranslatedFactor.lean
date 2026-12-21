import ACSP.OddReflectProjection
import ACSP.HamiltonTateQuotient
import ACSP.CurveOddOrder

/-! # The bundle on each translated copy of the complementary factor -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField LocalFrameMap
noncomputable section
open scoped Classical
variable {F I J k G : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup G] {W : TatePower F I k J} (q : TateQuotient W G)
    [Fintype J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [IsReduced X.left] [IsAlgClosed k]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    {L : X.left.Modules} {N : Y.left.Modules}
    {A : Type} [AddCommGroup A] (V : PicardValues L A)
    (i : Y ⟶ X) (r : X ⟶ Y) (split : i ≫ r = 𝟙 Y)
    (e : AddMonoid.End G) (s : X ⟶ X)
    (idem : ∀ z, e (e z) = e z)
    (proj : ∀ z, u (.ofAdd z) ≫ r ≫ i = u (.ofAdd (z - e z)))
    (act : ∀ z, u (.ofAdd z) ≫ s = u (.ofAdd (z - (e z + e z))))
    (inv : ∀ f : X ⟶ X, V.value (f ≫ s) = V.value f)
    (base : N ≅ (Scheme.Modules.pullback i.left).obj L)
set_option maxHeartbeats 1200000

omit [IsAlgClosed k] in
include q in
theorem odd_order (x : G) : ∃ n : ℕ, Odd n ∧ n • x = 0 := by
  obtain ⟨y,rfl⟩ := q.onto x
  obtain ⟨n,o,h⟩ := HamiltonCurve.power_odd y
  exact ⟨n,o,by rw [← map_nsmul,h,map_zero]⟩

include q split idem proj act inv base in
theorem translated_factor (x : e.range) :
    Nonempty ((Scheme.Modules.pullback (sliceAt u e.range.subtype i x).left).obj L ≅ N) := by
  obtain ⟨n,o,h⟩ := q.odd_order x.val
  have kill : (u (.ofAdd x.val))^n = 1 := by
    rw [← map_pow,← ofAdd_nsmul,h,ofAdd_zero,map_one]
  have fix : e x.val = x.val := by
    obtain ⟨z,hz⟩ := x.property
    rw [← hz]
    exact idem z
  have t := reflect_projection u e (r ≫ i) s idem proj act x.val fix
  obtain ⟨a⟩ := V.restrict_translate i r split _ o kill (by rw [← t, inv])
  exact ⟨a ≪≫ base.symm⟩

def reflectedSlices [GrpObj Y] (line : locallyFreeOne N) (aff : affineAcyclic N)
    (levels : ∀ j, affineAcyclic (OddCohomology.bundle N j)) :
    SliceBundle u e.range.subtype i L N where
  iso x := if h : x = 0 then
      eqToIso (congrArg (fun a : Y ⟶ X => (Scheme.Modules.pullback a.left).obj L)
        (h ▸ slice_zero u e.range.subtype i : sliceAt u e.range.subtype i x = i)) ≪≫ base.symm
    else (q.translated_factor u V i r split e s idem proj act inv base x).some
  line := line
  affine := aff
  levels := levels

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
