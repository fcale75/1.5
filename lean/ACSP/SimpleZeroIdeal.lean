import ACSP.SimpleZeroAffine

/-! # Vanishing of a section with a simple zero kills the whole point ideal -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap RationalValue
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {k G : Type} [Field k] [Zero G] {X Y : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : G → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules} {f : Y ⟶ X}

namespace PointFrames
variable (D : PointFrames p r L) {s : Sections p L ⊤}

theorem at_origin (zero : D.ZeroLocus s) : (pull (r 0) L).app ⊤ s = 0 := by
  obtain ⟨a,ha,ev⟩ := D.expansion 0 (D.frame 0).mem le_top le_rfl s
  exact SectionDivisor.pull_zero (top_unique (over_open _ (D.frame 0).mem))
    ha (value_app_zero _ (ev.trans zero.1))

theorem through_origin (zero : D.ZeroLocus s)
    (g : Y ⟶ Spec (CommRingCat.of k)) : (pull (g ≫ r 0) L).app ⊤ s = 0 := by
  let i := Iso.refl ((Scheme.Modules.pullback (r 0)).obj L)
  rw [← SectionDivisor.composite_zero i]
  rw [(SectionDivisor.along_zero i s).mpr (D.at_origin zero)]
  exact map_zero ((pull g ((Scheme.Modules.pullback (r 0)).obj L)).app ⊤).hom

theorem kills_ideal [JacobsonSpace X] (zero : D.ZeroLocus s) (simple : D.DividesAtZero s)
    (h : (pull f L).app ⊤ s = 0) (mem : origin (r 0) ∈ U)
    {u : Γ(L,U)} (fr : LocalFrameMap.FrameOn L U u) {b : Γ(X,U)}
    (van : value (r 0) mem b = 0) :
    f.appLE U ⊤ (D.image_at_zero zero h mem) b = 0 := by
  have z : D.ev 0 mem (b • u) = 0 := by rw [D.ev_mul,van,zero_mul]
  obtain ⟨V,i,m,a,eq⟩ := simple U mem _ z
  let t := X.presheaf.map (homOfLE i).op
  have left : t b • LocalFrameMap.res L i u = a • LocalFrameMap.res L le_top s := by
    unfold LocalFrameMap.res at eq
    rw [L.map_smul] at eq
    exact eq
  have nil : f.app V (t b) = 0 := by
    apply pull_annihilates (frame_restrict fr i)
    have nat := LocalFrameMap.naturality (pull f L) (le_top : V ≤ ⊤) s
    rw [h,map_zero] at nat
    have v := LocalFrameMap.pull_smul (M := L) f a
      (LocalFrameMap.res L (le_top : V ≤ ⊤) s)
    change LocalFrameMap.pullSection f L V (LocalFrameMap.res L le_top s) = 0 at nat
    rw [nat,smul_zero] at v
    rw [left]
    exact v
  have sub := D.image_at_zero zero h m
  have e : t ≫ f.appLE V ⊤ sub = f.appLE U ⊤ (D.image_at_zero zero h mem) :=
    f.map_appLE sub _
  rw [← e]
  change Y.presheaf.map (homOfLE sub).op (f.app V (t b)) = 0
  rw [nil,map_zero]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
