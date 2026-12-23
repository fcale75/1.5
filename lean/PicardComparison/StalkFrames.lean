import StalkSections

/-! # Local trivializations and transition functions -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} (L : X.Line) {U V : X.Opens}
attribute [local instance] sectionsModule

theorem frame {u : X.Rawˣ} (hu : L.RegOn U u.val) :
    LocalFrameMap.FrameOn (bundle L) U (make L hu) := by
  intro V h
  change Function.Bijective (fun a : Γ(X,V) => a • rest L h (make L hu))
  constructor
  · intro a b eq
    apply X.germOs_ext
    intro x hx
    have e := congrArg (fun s : Sec L V => val L s x hx) eq
    exact (u.isUnit.map (Pi.evalRingHom X.Os x)).isRegular.right e
  · intro s
    let t : X.Raw := s.extend
    have hr : X.RegOn V (↑(u⁻¹) * t) := by
      apply X.regOn_𝒪.mp
      intro x hx
      exact (LineBundle.RegAt.frame_iff (R := X.𝒪) (u := u) (hu (h hx))).mp (regular L s hx)
    refine ⟨hr.sectionOf,sec_ext L ?_⟩
    intro x hx
    change X.germOs V x hx hr.sectionOf * u.val x = val L s x hx
    rw [hr.germOs_sectionOf]
    change (↑(u⁻¹) * t * u.val : X.Raw) x = _
    rw [mul_comm _ u.val,Units.mul_inv_cancel_left]
    exact s.extend_of_mem hx

theorem line : locallyFreeOne (bundle L) := by
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨W,hx,h⟩ := LineBundle.RegAt.exists_regOn hu
  exact ⟨W,hx,_,frame L (u := u) h⟩

variable {ι : Type} {W : ι → X.Opens}
    (u : ι → X.Rawˣ) (hu : ∀ i, L.RegOn (W i) (u i).val)

def atlas (hu : ∀ i, L.RegOn (W i) (u i).val) : LineAtlas (bundle L) W where
  e i := make L (hu i)
  basis i := frame L (u := u i) (hu i)

theorem ratio {i j : ι} (a : U ≤ W i) (b : U ≤ W j) (x : X) (hx : x ∈ U) :
    X.germOs U x hx ((atlas L u hu).ratio a b) * (u j).val x = (u i).val x :=
  congrArg (fun s : Sec L U => val L s x hx) ((atlas L u hu).change a b)

theorem charts : ∃ (W : X → X.Opens) (u : X → X.Rawˣ),
    (∀ x, x ∈ W x) ∧ ∀ x, L.RegOn (W x) (u x).val := by
  choose u hu using L.exists_frame'
  choose W inside reg using fun x => LineBundle.RegAt.exists_regOn (hu x)
  exact ⟨W,u,inside,reg⟩

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines
