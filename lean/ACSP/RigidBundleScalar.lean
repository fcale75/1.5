import ACSP.CechPointMap
import ACSP.BundleTransition
import ACSP.LineFiberScalar

/-! # A map between isomorphic line bundles on a proper integral variety

If a map L → f_*M corresponds to an isomorphism f*L ≃ M, every
other map differs from it by a constant on the source of f.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000
variable {Y : Scheme.{0}} {w : Y} {v : Y ⟶ Y} {E : Atlas Y v w}
    {q : Y ⟶ Spec (CommRingCat.of k)} {f : Y ⟶ X} {T : ShortComplex Y.Modules}

open Scheme.Modules

theorem line_of_free {M : Y.Modules} (free : LocalFrameMap.locallyFreeOne M) :
    LineBundle M := by
  intro x
  obtain ⟨U,hx,t,ht⟩ := free x
  refine ⟨U,hx,t,?_,ht⟩
  have g := ht U le_rfl
  change TensorFrame.Generator Γ(Y,U) (M.presheaf.map (𝟙 (Opposite.op U)) t) at g
  rw [M.presheaf.map_id] at g
  exact g

theorem constant_endomorphism [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {e : Spec (CommRingCat.of k) ⟶ Y} (rat : e ≫ q = 𝟙 _)
    {M : Y.Modules} (free : LocalFrameMap.locallyFreeOne M) (a : M ⟶ M) :
    ∃ c, a = scalarMap q M c := by
  obtain ⟨z,hz⟩ := (line_of_free free).scalar a
  obtain ⟨c,hc⟩ := global_constant rat z
  refine ⟨c,?_⟩
  ext U x
  rw [hz,hc]
  rfl

theorem along_constant [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {e : Spec (CommRingCat.of k) ⟶ Y} (rat : e ≫ q = 𝟙 _)
    {L : X.Modules} {M : Y.Modules} (free : LocalFrameMap.locallyFreeOne M)
    (i : (pullback f).obj L ≅ M) (b : L ⟶ (pushforward f).obj M) :
    ∃ c, b = alongSection i ≫ (pushforward f).map (scalarMap q M c) := by
  let H := pullbackPushforwardAdjunction f
  let d := (H.homEquiv L M).symm b
  obtain ⟨c,hc⟩ := constant_endomorphism rat free (i.inv ≫ d)
  have hd : i.hom ≫ scalarMap q M c = d := by rw [← hc,Iso.hom_inv_id_assoc]
  refine ⟨c,?_⟩
  change b = H.homEquiv L M i.hom ≫ (pushforward f).map _
  rw [← H.homEquiv_naturality_right,hd]
  exact ((H.homEquiv L M).apply_symm_apply b).symm

end
end ACSP.Inversion.ProjectivePair.Cech

