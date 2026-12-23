import ACSP.EulerBoundsOfExtension
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}


theorem local_denominator {V : X.Opens} (aff : IsAffineOpen V)
    (a : Γ(X,V)) (cut : X.basicOpen a = V ⊓ U) (b : Γ(X,U)) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ (P : X.Modules) (e : Γ(P,V)) (t : Γ(P,⊤)),
      LocalFrameMap.res _ le_top t = a^m • e →
      ∃ z : Γ(P,V), LineExtension.Agree z (b • LocalFrameMap.res P (show U ≤ ⊤ from le_top) t) := by
  let h := X.basicOpen_le a
  have j : X.basicOpen a ≤ U := cut.le.trans inf_le_right
  let d := X.presheaf.map (homOfLE j).op b
  obtain ⟨n,c,hc⟩ := exists_eq_pow_mul_of_isAffineOpen X V aff a d
  have eq : X.presheaf.map (homOfLE h).op c = (X.presheaf.map (homOfLE h).op a)^n * d := hc
  refine ⟨n,fun m hm P e t ht => ⟨(a^(m-n)*c) • e,?_⟩⟩
  have lift : LocalFrameMap.res P h ((a^(m-n)*c) • e) =
      LocalFrameMap.res P j (b • LocalFrameMap.res P le_top t) := by
    have et : LocalFrameMap.res P j (LocalFrameMap.res P le_top t) =
        LocalFrameMap.res P h (a^m • e) := by
      rw [← ht]
      unfold LocalFrameMap.res
      rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]
    unfold LocalFrameMap.res at et ⊢
    rw [P.map_smul,P.map_smul,et,P.map_smul,map_mul,map_pow,eq,← mul_assoc,← pow_add,
      Nat.sub_add_cancel hm,map_pow,← mul_smul]
    rw [mul_comm _ d]
  intro W v u
  have w : W ≤ X.basicOpen a := (le_inf v u).trans cut.ge
  have eqw := congrArg (LocalFrameMap.res P w) lift
  unfold LocalFrameMap.res at *
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice] at eqw
  exact eqw

end
end ACSP.Polarization.Euler
