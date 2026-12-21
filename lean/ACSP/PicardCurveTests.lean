import ACSP.PicardOriginDegree
import ACSP.CurveDoubleMatrix
import ACSP.HomOfPoints

/-! # Two origin-preserving curve maps suffice for the four tests -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
open HamiltonCurve
open scoped Classical Quaternion
noncomputable section
variable {k A : Type} [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup A]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {v : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {P : PicardSystem E.left A} (O : OriginClass v P) (w : Omega k)
set_option maxHeartbeats 2200000

def OriginClass.realizes (f : AddMonoid.End (Points k)) : Prop :=
  ∃ u : E ⟶ E, P.pullClass P u.left O.base = O.base ∧
    ∀ x : Points k, v (.ofAdd x) ≫ u = v (.ofAdd (f x))

omit [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
theorem OriginClass.realizes_mul {f g : AddMonoid.End (Points k)}
    (left : O.realizes f) (right : O.realizes g) : O.realizes (f*g) := by
  obtain ⟨l,hl,el⟩ := left
  obtain ⟨r,hr,er⟩ := right
  refine ⟨r ≫ l,?_,fun x => ?_⟩
  · rw [Over.comp_left,P.pull_comp P P,hl,hr]
  rw [← Category.assoc,er,el]
  rfl

omit [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
theorem OriginClass.four (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) {g : ℍ[ℤ]} (h : Omega.basisTest g) :
    O.realizes (w.integral g) := by
  rcases h with rfl|rfl|rfl|rfl
  · rw [map_one]
    exact ⟨𝟙 _,P.pull_id _,fun x => Category.comp_id _⟩
  · rw [Omega.integral,Trace.lift]
    simpa [Trace.sum,Omega.basis] using left
  · rw [Omega.integral,Trace.lift]
    simpa [Trace.sum,Omega.basis] using right
  rw [Omega.integral,Trace.lift]
  simpa [Trace.sum,Omega.basis] using O.realizes_mul left right

theorem OriginClass.test_map (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) {g : ℍ[ℤ]} (h : Omega.basisTest g) :
    ∃ u : E ⟶ E, IsMonHom u ∧
      (∀ x : Points k, v (.ofAdd x) ≫ u = v (.ofAdd (w.integral g x))) ∧
      ∀ x, P.pullClass P u.left (O.delta x) = O.delta (w.integral (star g) x) := by
  obtain ⟨u,b,e⟩ := O.four w left right h
  have := SquareZero.hom_of_labels v v u (w.integral g) e
  refine ⟨u,this,e,fun x => O.dual u b _ _ ?_⟩
  rw [e]
  change v (.ofAdd ((w.integral g * w.integral (star g)) x)) = _
  rw [← map_mul,h.norm,map_one]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
