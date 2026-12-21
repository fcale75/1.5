import ACSP.RigidBundleScalar

/-! # The trivialization at the origin fixes the scalar -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000
variable {Y : Scheme.{0}} {w : Y} {v : Y ⟶ Y} {E : Atlas Y v w}
    {q : Y ⟶ Spec (CommRingCat.of k)} {f : Y ⟶ X} {T : ShortComplex Y.Modules}

open Scheme.Modules
namespace PointSequence.Rigid
variable {A : PointSequence p D S} {B : PointSequence q E T}
    {a b : S.X₂ ⟶ (pushforward f).obj T.X₂}

theorem scalar_one (r : Rigid A B a) (t : Rigid A B b)
    (c : k) (eq : b = a ≫ (pushforward f).map (scalarMap q T.X₂ c)) : c = 1 := by
  obtain ⟨u,hu,eu⟩ := r
  obtain ⟨v,hv,ev⟩ := t
  have : Epi S.g := A.ex.epi_g
  have he : v = u ≫ (pushforward f).map (scalarMap q T.X₃ c) := by
    apply (cancel_epi S.g).mp
    rw [← hv,eq,Category.assoc,← CategoryTheory.Functor.map_comp,scalar_natural,
      CategoryTheory.Functor.map_comp,← Category.assoc,hu,Category.assoc]
  rw [he] at ev
  change onSections q (scalarMap q T.X₃ c) ⊤ (u.app ⊤ (A.trivialize 1)) = B.trivialize 1 at ev
  rw [eu,scalarMap_apply,← _root_.map_smul,smul_eq_mul,mul_one] at ev
  exact B.trivialize.injective ev

theorem equal [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {e : Spec (CommRingCat.of k) ⟶ Y} (rat : e ≫ q = 𝟙 _)
    (free : LocalFrameMap.locallyFreeOne T.X₂)
    (r : Rigid A B a) (t : Rigid A B b)
    (iso : ∃ i : (pullback f).obj S.X₂ ≅ T.X₂, a = alongSection i) : b = a := by
  obtain ⟨i,rfl⟩ := iso
  obtain ⟨c,hc⟩ := along_constant rat free i b
  have e1 : scalarMap q T.X₂ 1 = 𝟙 T.X₂ := by
    ext U x
    change scalars q U 1 • x = x
    rw [map_one,one_smul]
  rw [r.scalar_one t c hc,e1,CategoryTheory.Functor.map_id,Category.comp_id] at hc
  exact hc

end PointSequence.Rigid

end
end ACSP.Inversion.ProjectivePair.Cech

