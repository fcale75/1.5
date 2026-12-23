import DualInvariance
import DualAssembly
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualTorsion
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Eval

/-! # A class with an algebraically trivial multiple lies on the dual -/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open ACSP.Polarization Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2000000
attribute [local implicit_reducible] AGp.over
variable {k : Type} [Field k] {A D : AGp (Sp k)}
    {p : AGp.Bi A D}
local notation "pt" => Over.mk (𝟙 (Sp k))
open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods



variable [IsAlgClosed k] [DualExistence]

theorem divisible_sec (a : D.AbVar) {n : ℕ} (hn : n ≠ 0) (x : Sec D (𝟙 (Sp k))) :
    ∃ y, n • y = x := by
  let s : (Sp k).pt k := ⟨𝟙 (Sp k)⟩
  have := (a.mul_k n hn).surj
  obtain ⟨y,hy⟩ := (n • 𝟙 D).ac_surjective s (Sec.toPt (q := s) x)
  refine ⟨Sec.ofPt y, (Sec.toPt (q := s)).injective ?_⟩
  rw [← Sec.map_id (Sec.ofPt y), ← Sec.map_nsmulHom, Sec.toPt_map]
  exact (congrArg ((n • 𝟙 D).pt s) (Sec.toPt.apply_symm_apply y)).trans hy

theorem of_multiple (h : IsDual A D p) (q : A.alg.X.Pic) {n : ℕ} (hn : n ≠ 0)
    (triv : AlgTrivial A.alg (n • q)) : q ∈ (fibreHom h.rep).range := by
  obtain ⟨x,hx⟩ := (h.rep.mem_range_onField (SFT.Cart.id A.alg) _).mpr triv
  rw [h.rep.onField_eq] at hx
  obtain ⟨y,rfl⟩ := divisible_sec h.right hn x
  have e : p.row (n • y) = n • q :=
    (atPoint p (secOver D pt (n • y))).symm.trans hx
  rw [h.bi_core.row_nsmul] at e
  obtain ⟨z,_,hz⟩ := h.torsion_core hn (q - p.row y)
    (by rw [smul_sub,e,sub_self])
  refine ⟨Additive.ofMul (secOver D pt (z+y)),?_⟩
  change (atPt A.alg (secOver D pt (z+y))).picMap p = q
  rw [atPoint]
  change p.row (z+y) = q
  rw [h.bi_core.row_add,hz,sub_add_cancel]

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.of_multiple
