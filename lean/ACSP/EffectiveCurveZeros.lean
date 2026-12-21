import ACSP.EffectiveCurveSection

/-! # A section of a nontrivial class has a zero, while a nonzero
section of the trivial class has none. -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {A : Type} [AddCommGroup A] (P : PicardSystem C.left A)
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace Divisor

omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem has_zero {b : A} (hb : b ≠ 0) (s : Cech.Sections C.hom (P.rep b) ⊤) :
    ∃ x, valAt c P b x s = 0 := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  by_contra! h
  let D := frames c P b
  choose U i mem gen using fun x => (D.ev_ne x (U := ⊤) trivial s).mp (h x)
  apply hb
  apply P.zero_of_frame (v := s)
  apply frame_of_near
  intro z hz
  obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (PointFrames.covers U mem D.cover hz)
  exact ⟨U x,i x,hx,gen x⟩

omit [CharP k 2] in
theorem no_zero (s : Cech.Sections C.hom (P.rep 0) ⊤) (x y : Points k)
    (hx : valAt c P 0 x s ≠ 0) : valAt c P 0 y s ≠ 0 := by
  obtain ⟨u,hu⟩ := P.unit_section
  obtain ⟨r,hr⟩ := (DeckValue.gen hu).2 s
  obtain ⟨d,hd⟩ := global_constant ((frames c P 0).rat 0) r
  have eq : r = scalars C.hom ⊤ d := by
    have he := hd ⊤
    change C.left.presheaf.map (𝟙 (.op ⊤)) r = _ at he
    rw [C.left.presheaf.map_id] at he
    exact he
  rw [eq] at hr
  have hs : s = d • (show Cech.Sections C.hom (P.rep 0) ⊤ from u) := hr.symm
  rw [hs,map_smul,smul_eq_mul] at hx ⊢
  exact mul_ne_zero (mul_ne_zero_iff.mp hx).1
    (((frames c P 0).ev_ne y (U := ⊤) trivial u).mpr ⟨⊤,le_rfl,trivial,hu⟩)

omit [CharP k 2] in
theorem negative {a : A} {u : Cech.Sections C.hom (P.rep a) ⊤}
    (x y : Points k) (hx : valAt c P a x u ≠ 0) (hy : valAt c P a y u = 0) :
    ¬ effective c P (-a) := by
  rintro ⟨s,w,hw⟩
  obtain ⟨z,hz⟩ := common_point c P hx hw
  have T := P.product a (-a)
  rw [add_neg_cancel] at T
  have nz := no_zero c P _ z y ((product_ne c P T u s z).mpr hz)
  exact ((product_ne c P T u s y).mp nz).1 hy

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
