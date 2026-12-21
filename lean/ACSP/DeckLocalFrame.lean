import ACSP.DeckLocalSection
import ACSP.LineFrameNear

/-! # The local sections agree under restriction and generate the line -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000
variable (T : TensorPairing L P M) (i : (pullback f).obj M ≅ (pullback f).obj L)

variable {l : Γ(L,U)} {d : Γ(P,U)} {s : Γ((pullback f).obj P,f ⁻¹ᵁ U)}

theorem restrict (v : represents T i l d s) (j : V ≤ U) :
    represents T i (LocalFrameMap.res L j l) (LocalFrameMap.res P j d)
      (LocalFrameMap.res (directImage P f) j s) := by
  obtain ⟨c,hc,rfl⟩ := v
  let b := homOfLE (f.preimage_mono j)
  refine ⟨X.presheaf.map b.op c,?_,?_⟩
  · have h := congrArg (fun z => ((pullback f).obj L).presheaf.map b.op z) hc
    dsimp only at h
    rw [((pullback f).obj L).map_smul] at h
    have h₁ : ((pullback f).obj L).presheaf.map b.op (image T i l d) =
        image T i (LocalFrameMap.res L j l) (LocalFrameMap.res P j d) := by
      rw [image,image,T.natural]
      exact alongSection_res i j _
    rw [h₁] at h
    exact h.trans (LocalFrameMap.naturality (LocalFrameMap.pull f L) j l).symm
  · change _ = ((pullback f).obj P).presheaf.map b.op (c • LocalFrameMap.pullSection f P U d)
    rw [((pullback f).obj P).map_smul]
    exact congrArg (fun t => X.presheaf.map b.op c • (t : Γ((pullback f).obj P,f ⁻¹ᵁ V))) (LocalFrameMap.naturality (LocalFrameMap.pull f P) j d)

theorem coefficient_unit {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]
    {u v : Q} (hu : TensorFrame.Generator R u) (hv : TensorFrame.Generator R v)
    {c : R} (eq : c • u = v) : IsUnit c := by
  obtain ⟨b,hb⟩ := hv.2 u
  change b • v = u at hb
  have e : b*c = 1 := hu.1 (by change (b*c) • u = (1 : R) • u; rw [mul_smul,eq,hb,one_smul])
  exact ⟨⟨c,b,(mul_comm _ _).trans e,e⟩,rfl⟩

theorem generates (v : represents T i l d s)
    (hl : LocalFrameMap.FrameOn L U l) (hd : LocalFrameMap.FrameOn P U d) :
    LocalFrameMap.FrameOn ((pullback f).obj P) (f ⁻¹ᵁ U) s := by
  obtain ⟨c,hc,rfl⟩ := v
  have unit := coefficient_unit (basis T i hl hd) (LocalFrameMap.pull_generator f hl) hc
  intro W b
  unfold LocalFrameMap.res
  rw [((pullback f).obj P).map_smul]
  exact TensorFrame.scale_unit (inverseImage_frame f hd W b)
    (unit.map (X.presheaf.map (homOfLE b).op).hom)

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
