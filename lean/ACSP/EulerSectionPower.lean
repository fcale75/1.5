import ACSP.EulerBoundsOfExtension
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

open PicardSystem PointFrames
variable {B : Type} [AddCommGroup B]

/-- Take the same power in every trivialization, with no choice of a
strictly associative tensor product of the representatives. -/
theorem section_power (Q : PicardSystem X B) (a : B) (s : Γ(Q.rep a,⊤))
    (n : ℕ) (pos : 0 < n) :
    ∃ t : Γ(Q.rep (n • a),⊤), ∀ (V : X.Opens) (e : Γ(Q.rep a,V)), FrameOn (Q.rep a) V e →
      ∀ c : Γ(X,V), LocalFrameMap.res _ le_top s = c • e →
        ∃ u, FrameOn (Q.rep (n • a)) V u ∧ LocalFrameMap.res _ le_top t = c^n • u := by
  induction n, pos using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 from rfl,one_smul]
    exact ⟨s,fun _ e he _ eq => ⟨e,he,by rw [pow_one,eq]⟩⟩
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := ih
    rw [succ_nsmul]
    let T := Q.product (n • a) a
    refine ⟨T.mul ⊤ t s,fun V e he c eq => ?_⟩
    obtain ⟨u,hu,eu⟩ := ht V e he c eq
    refine ⟨_,product_frame T hu he,?_⟩
    rw [← T.natural,eu,eq,map_smul (T.mul V),LinearMap.smul_apply,map_smul,pow_succ,mul_smul]

theorem basic_of_cut {s : Γ(M,⊤)} (cut : locus M s = U)
    {V : X.Opens} {e : Γ(M,V)} (fr : FrameOn M V e)
    {c : Γ(X,V)} (eq : LocalFrameMap.res _ le_top s = c • e) :
    X.basicOpen c = V ⊓ U := by
  ext x
  by_cases hx : x ∈ V
  · change x ∈ X.basicOpen c ↔ x ∈ V ∧ x ∈ U
    rw [and_iff_right hx,← generates_basic fr,← eq]
    exact (generates_restrict le_top x hx s).trans
      (show x ∈ locus _ s ↔ x ∈ U by rw [cut]; rfl)
  · exact iff_of_false (fun h => hx (X.basicOpen_le c h)) (fun h => hx h.1)

end
end ACSP.Polarization.Euler
