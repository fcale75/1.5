import ACSP.PointImageUnit
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Clearing denominators for a section in a local frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {L : X.Modules} {U V W B : X.Opens}

set_option maxHeartbeats 800000

namespace LineExtension
open LocalFrameMap

def Agree (x : Γ(L,V)) (y : Γ(L,B)) : Prop :=
  ∀ W : X.Opens, ∀ a : W ≤ V, ∀ b : W ≤ B,
    LocalFrameMap.res L a x = LocalFrameMap.res L b y

def multiple (f : Γ(X,U)) (x : Γ(L,X.basicOpen f)) (n : ℕ) : Γ(L,X.basicOpen f) :=
  (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f)^n • x

theorem local_multiple (f : Γ(X,U)) (x : Γ(L,X.basicOpen f)) (a : V ≤ U)
    (aff : IsAffineOpen V) {e : Γ(L,V)} (fr : LocalFrameMap.FrameOn L V e) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ t : Γ(L,V), Agree t (multiple f x m) := by
  let g := X.presheaf.map (homOfLE a).op f
  have hg : X.basicOpen g = V ⊓ X.basicOpen f := Scheme.basicOpen_res _ _ _
  have b := X.basicOpen_le g
  have c : X.basicOpen g ≤ X.basicOpen f := hg.le.trans inf_le_right
  obtain ⟨d,hd⟩ := (fr _ b).2 (LocalFrameMap.res L c x)
  obtain ⟨n,y,hy⟩ := exists_eq_pow_mul_of_isAffineOpen X V aff g d
  have hy' : X.presheaf.map (homOfLE b).op y =
      (X.presheaf.map (homOfLE b).op g)^n * d := hy
  refine ⟨n,fun m hm => ⟨(g^(m-n) * y) • e,?_⟩⟩
  have lift : LocalFrameMap.res L b ((g^(m-n) * y) • e) =
      LocalFrameMap.res L c (multiple f x m) := by
    change d • LocalFrameMap.res L b e = LocalFrameMap.res L c x at hd
    have eq : X.presheaf.map (homOfLE c).op
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) =
        X.presheaf.map (homOfLE b).op g := by
      unfold g
      rw [← Functor.map_comp_apply,← Functor.map_comp_apply]
      rfl
    unfold multiple LocalFrameMap.res at *
    rw [L.map_smul,L.map_smul,map_mul,map_pow,hy',map_pow,eq,
      ← mul_assoc,← pow_add,Nat.sub_add_cancel hm,mul_smul,hd]
  intro W w v
  have l : W ≤ X.basicOpen g := (le_inf w v).trans hg.ge
  have r := congrArg (LocalFrameMap.res L l) lift
  unfold LocalFrameMap.res at *
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice] at r
  exact r

end LineExtension

end
end ACSP.Inversion.ProjectivePair.Cech

