import ACSP.CurvePullAbscissa
import ACSP.CubicFromWeierstrass

/-! # Endomorphisms of the group curve act rationally on the line of abscissae -/
namespace ACSP.Inversion.ProjectivePair.Cech.CubicAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
open HamiltonCurve Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : CubicAffine p c) (rat : ∀ P, c P ≫ p = 𝟙 _)
set_option maxHeartbeats 1900000

variable [IsAlgClosed k]
include H rat in
theorem rational_x (f : AddMonoid.End (Points k)) (g : X ⟶ X)
    (acts : ∀ P, c P ≫ g = c (f P)) : Abscissa.RationalX f := by
  intro nz
  obtain ⟨s,u,v,e,le,nonzero⟩ := H.basic_domain acts nz
  obtain ⟨n,w,h⟩ := H.pull_x acts s le
  obtain ⟨t,ht⟩ := H.coordinates rat s
  obtain ⟨a,ha⟩ := H.coordinates rat w
  have nt : t ≠ 0 := by
    intro z
    exact nonzero ((ht u v e).trans (by rw [z,map_zero]))
  refine Abscissa.invariant_fraction (f := f) a (t^n) ?_ ?_ nz
  · intro z
    have q := congrArg (Pole.value e) z
    rw [map_pow,map_zero] at q
    exact pow_ne_zero n (show Pole.value e t ≠ 0 by rwa [← ht]) q
  filter_upwards [Abscissa.nonvanishing nt] with x hx
  intro y hy
  have eq := h _ (H.on x y hy) (by rw [ht]; exact hx y hy)
  rw [ha,map_pow,ht] at eq
  rw [map_pow]
  exact eq

end
end ACSP.Inversion.ProjectivePair.Cech.CubicAffine

namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))

theorem curveEnd.rank_bound
    (H : CubicAffine Z.hom (fun x => (u (.ofAdd x)).left)) :
    Module.rank ℤ (curveEnd u) ≤ 4 := by
  apply Abscissa.rank_four
  intro f
  obtain ⟨g,act⟩ := f.property
  exact H.rational_x (fun _ => Over.w _) f.val g.left fun P =>
    congrArg Over.Hom.left (act P)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
