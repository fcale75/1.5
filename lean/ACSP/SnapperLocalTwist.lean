import ACSP.EulerSectionPower
import ACSP.SnapperGenerated

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap PicardSystem PointFrames
variable {B : Type} [AddCommGroup B] {U V : X.Opens}

theorem local_twist (aff : IsAffineOpen V) (a : Γ(X,V)) (cut : X.basicOpen a = V ⊓ U)
    {w : Γ(N,V)} (fr : FrameOn N V w) (x : Γ(N,U)) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ (P R : X.Modules) (T : TensorPairing P N R)
      (e : Γ(P,V)) (t : Γ(P,⊤)), LocalFrameMap.res _ le_top t = a^m • e →
      ∃ z : Γ(R,V), LineExtension.Agree z (T.mul U (LocalFrameMap.res _ le_top t) x) := by
  let h := X.basicOpen_le a
  have j : X.basicOpen a ≤ U := cut.le.trans inf_le_right
  obtain ⟨d,hd⟩ := (fr _ h).2 (LocalFrameMap.res N j x)
  change d • LocalFrameMap.res N h w = _ at hd
  obtain ⟨n,c,hc⟩ := exists_eq_pow_mul_of_isAffineOpen X V aff a d
  have eq : X.presheaf.map (homOfLE h).op c = (X.presheaf.map (homOfLE h).op a)^n * d := hc
  refine ⟨n,fun m hm P R T e t ht => ⟨(a^(m-n)*c) • T.mul V e w,?_⟩⟩
  have lift : LocalFrameMap.res R h ((a^(m-n)*c) • T.mul V e w) =
      LocalFrameMap.res R j (T.mul U (LocalFrameMap.res P le_top t) x) := by
    have et : LocalFrameMap.res P j (LocalFrameMap.res P le_top t) =
        LocalFrameMap.res P h (a^m • e) := by
      rw [← ht,LineAtlas.restrict_twice,LineAtlas.restrict_twice]
    rw [← T.natural,et,← hd]
    unfold LocalFrameMap.res
    rw [R.map_smul,P.map_smul,map_mul,map_pow,eq,← mul_assoc,← pow_add,
      Nat.sub_add_cancel hm,map_pow,map_smul (T.mul _),LinearMap.smul_apply,map_smul,
      ← mul_smul,T.natural]
  intro W v u
  have le : W ≤ X.basicOpen a := (le_inf v u).trans cut.ge
  have eqw := congrArg (LocalFrameMap.res R le) lift
  rw [LineAtlas.restrict_twice,LineAtlas.restrict_twice] at eqw
  exact eqw

end
end ACSP.Polarization.Snapper
