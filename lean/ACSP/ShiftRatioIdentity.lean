import ACSP.ShiftRatioChange

namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2100000
variable {k : Type} [Field k] {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {P : Coefficients C A} {Q : Coefficients D B}

theorem ratio_at_target {r s : Map C C} {e : r.f ≫ s.f = s.f ≫ r.f} {z : Aˣ}
    (hz : r.HasRatio P s e z) {u : C.X ⟶ C.X} (p : r.f ≫ s.f = u) (q : s.f ≫ r.f = u) :
    chain p s.lift r.lift = P.multiply z.val ≫ chain q r.lift s.lift := by
  cases q
  exact hz

theorem ratio_identity (line : LineBundle C.L) (bij : Function.Bijective P.sections)
    (r s : Map C C) [IsIso r.lift] [IsIso s.lift] (one : r.f = 𝟙 _)
    (over : s.overRing P P (AlgHom.id k A)) {e : r.f ≫ s.f = s.f ≫ r.f} {z : Aˣ}
    (hz : r.HasRatio P s e z) : z.val = 1 := by
  obtain ⟨f,v,t⟩ := r
  change f = 𝟙 _ at one
  subst f
  have h := ratio_at_target hz (Category.id_comp s.f) (Category.comp_id s.f)
  change chain (Category.id_comp s.f) s.lift t =
    P.multiply z.val ≫ chain (Category.comp_id s.f) t s.lift at h
  have : IsIso t := by assumption
  obtain ⟨a,ha⟩ := P.ratio line bij t ((pushforwardId C.X).inv.app C.L)
  have w : P.multiply a.val ≫ s.lift = s.lift ≫ (pushforward s.f).map (P.multiply a.val) :=
    s.commute P P _ over _
  rw [ha,pre_chain,chain_left_id,← mid_chain,← w,pre_chain,chain_right_id] at h
  apply P.faithful line bij.1
  rw [show P.multiply 1 = 𝟙 _ from by
    ext U x
    rw [Coefficients.app,map_one,one_smul]
    rfl]
  have : IsIso (P.multiply a.val) := by
    rw [show P.multiply a.val = t ≫ (pushforwardId C.X).hom.app C.L from by
      rw [ha,Category.assoc,Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm]
    infer_instance
  apply (cancel_mono (P.multiply a.val ≫ s.lift)).mp
  rw [Category.id_comp]
  exact h.symm

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
