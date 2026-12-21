import ACSP.CurveChartSection

/-! # A simple zero at infinity for the section glued from the charts -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve
namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginChart p c L)


variable (D : PointFrames p c L) {u : Sections p L ⊤} (hu : H.IsSection u)

include hu in
theorem simple_zero : D.DividesAtZero u := by
  intro U h s van
  let W := U ⊓ H.B
  let i : W ≤ U := inf_le_left
  let j : W ≤ H.B := inf_le_right
  have hw : origin (c 0) ∈ W := ⟨h,H.near⟩
  obtain ⟨a,ha⟩ := (H.frameB W j).2 (LocalFrameMap.res L i s)
  change a • LocalFrameMap.res L j H.e = LocalFrameMap.res L i s at ha
  have nonzero : D.ev 0 H.near H.e ≠ 0 :=
    (D.ev_ne _ _ _).mpr ⟨_,le_rfl,H.near,H.frameB⟩
  have zero : value (c 0) hw a = 0 := by
    have z := congrArg (D.ev 0 hw) ha
    rw [D.ev_mul,D.ev_restrict,D.ev_restrict,van] at z
    exact (mul_eq_zero.mp z).resolve_right nonzero
  obtain ⟨V,b,hv,d,hd⟩ := H.divide_coeff (D.rat 0) j hw a zero
  refine ⟨V,b.trans i,hv,d,?_⟩
  have hv₁ := congrArg (LocalFrameMap.res L b) ha
  have hv₂ := congrArg (LocalFrameMap.res L (b.trans j)) hu.2
  unfold localSection LocalFrameMap.res at hv₂
  rw [SectionProduct.restrict_twice,L.map_smul,← Functor.map_comp_apply] at hv₂
  unfold LocalFrameMap.res at hv₁ ⊢
  rw [L.map_smul,SectionProduct.restrict_twice,SectionProduct.restrict_twice,hd] at hv₁
  rw [← hv₁,hv₂,← mul_smul,mul_comm]
  rfl

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
