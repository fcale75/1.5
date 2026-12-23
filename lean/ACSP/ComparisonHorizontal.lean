import ACSP.ComparisonIndependence

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace ProjectivePair.Cech.LocalFrameMap
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme ComparisonPairing
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y W V : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : locallyFreeOne C.L) (t : Lift C D line)
    {H : (C.overSpace ⨯ Y).left.Modules} {M : C.X.Modules}
    (T : Family φ C.L H M) (l : locallyFreeOne H) (m : locallyFreeOne M)
local notation "G" => C.overSpace
variable [IsCommMonObj C.overSpace] (x : V ⟶ base k D.R)
local notation "r" => (prod.fst : V ⨯ G ⟶ V)
local notation "q" => (prod.snd : V ⨯ G ⟶ G)
local notation "A" => slicePoint φ (x ≫ D.inclusionMap)
local notation "B" => slicePoint φ (1 : V ⟶ G)
local notation "w₀" => ((r ≫ x) ≫ D.inclusionMap)

omit [IsCommMonObj C.overSpace] [GrpObj C.overSpace] [GrpObj Y] [IsMonHom φ] in
theorem slice_lift (y : V ⟶ G) :
    prod.lift (r ≫ y) (q ≫ φ) = slicePoint φ y := by
  apply prod.hom_ext
  · rw [prod.lift_fst,slicePoint,prod.map_fst]
  rw [prod.lift_snd,slicePoint,prod.map_snd]

/-- Translate by x on L and cancel the common M factor. -/
theorem horizontal_comparison :
    ∃ j : (Scheme.Modules.pullback (A).left).obj H ≅ (Scheme.Modules.pullback (B).left).obj H,
      ∀ {W : Over (Spec (CommRingCat.of k))} (p : W ⟶ V ⨯ G)
        (d : W ⟶ V) (z w a : W ⟶ G) (u v : W ⟶ G ⨯ Y)
        (_pd : p ≫ r = d) (_pz : p ≫ q = z)
        (_pw : (d ≫ x) ≫ D.inclusionMap = w)
        (pu : p ≫ A = u) (pv : p ≫ B = v)
        (hu : prod.lift w (z ≫ φ) = u) (hv : prod.lift (1 : W ⟶ G) (z ≫ φ) = v)
        (ha : w * z = a) (e : z * ((d ≫ x) ≫ D.inclusionMap) = a),
        (atPoint T l m hu ha).Respects (atPoint T l m hv (_root_.one_mul z))
          (Fiber.reindex (congrArg Over.Hom.left pu) (congrArg Over.Hom.left pv) j)
          (Iso.refl _) (move C D line t z (d ≫ x) a e) := by
  have hA : prod.lift w₀ (q ≫ φ) = A := by
    rw [Category.assoc]
    exact slice_lift C (φ := φ) _
  have hB : prod.lift (1 : V ⨯ G ⟶ G) (q ≫ φ) = B := by
    simpa only [comp_one] using slice_lift C (φ := φ) (1 : V ⟶ G)
  have e₀ : q * w₀ = w₀ * q := _root_.mul_comm _ _
  obtain ⟨j,hj⟩ := TensorPairing.cancel_second
    (atPoint T l m hA rfl) (atPoint T l m hB (_root_.one_mul q))
    (Iso.refl _) (move C D line t q (r ≫ x) (w₀ * q) e₀) (pullback_line_class (q).left m)
  refine ⟨j,?_⟩
  intro W p d z w a u v pd pz pw pu pv hu hv ha e
  have px : p ≫ r ≫ x = d ≫ x := by rw [← Category.assoc,pd]
  have fw : p ≫ w₀ = w := by rw [← Category.assoc,px,pw]
  have fa : p ≫ (w₀ * q) = a := by rw [comp_mul,fw,pz,ha]
  have h := specialize T l m p hA rfl hB (_root_.one_mul q)
    hu ha hv (_root_.one_mul z) fw pz pu fa (by rw [comp_one]) pz pv pz hj
  rw [reindex_identity,move_natural C D line t _ _ _ p z a (d ≫ x) e₀ e pz fa px] at h
  exact h

end
end ACSP.Inversion.UniversalShift
