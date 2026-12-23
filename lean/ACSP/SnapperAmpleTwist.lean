import ACSP.SnapperArbitrary
import ACSP.ChartLineCover

/-! # Large twists by an ample bundle are ample -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X : Scheme.{0}} [CompactSpace X] [AlgebraicGeometry.IsIntegral X]
    {A : Type} [AddCommGroup A] (P : PicardSystem X A) (a b : A)

theorem ample_generated (amp : ample (P.rep a)) (gen : generated P b) :
    ample (P.rep (a+b)) := by
  apply (ample_iff P _).mpr
  intro x
  obtain ⟨n,pos,V,hx,aff,cut,e,fr⟩ := Finiteness.refined_at amp (P.line b) x
  obtain ⟨s,hs⟩ := gen x
  have ff := fr V le_rfl
  rw [Euler.same_open] at ff
  obtain ⟨c,hc⟩ := ff.2 (LocalFrameMap.res _ le_top s)
  have eq : (V : Set X) ∩ locus _ s = X.basicOpen c := by
    ext y
    by_cases hy : y ∈ V
    · change y ∈ V ∧ GeneratesNear _ _ _ ↔ y ∈ X.basicOpen c
      rw [and_iff_right hy,← generates_restrict le_top y hy s,← generates_basic fr]
      change GeneratesNear _ y (LocalFrameMap.res _ le_top s) ↔ _
      rw [← hc]
    · exact iff_of_false (fun h => hy h.1) (fun h => hy (X.basicOpen_le c h))
  have m : x ∈ X.basicOpen c := by
    change x ∈ (X.basicOpen c : Set X)
    rw [← eq]
    exact ⟨hx,hs⟩
  refine ⟨n,pos,_,m,aff.basicOpen c,?_⟩
  rw [nsmul_add,← eq]
  exact cut.add ((show cuts P b (locus _ s) from ⟨s,rfl⟩).power pos)

theorem large_ample (amp : ample (P.rep a)) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ample (P.rep (n • a + b)) := by
  obtain ⟨m,_,_,g⟩ := generate_twist P a b amp
  refine ⟨m+1,fun n hn => ?_⟩
  have pos : 0 < n-m := by omega
  have e := ample_generated P _ _ (ample_power P a amp _ pos) g
  rwa [← add_assoc,← add_smul,Nat.sub_add_cancel (by omega : m ≤ n)] at e

end
end ACSP.Polarization.Snapper
