import ACSP.FrameReflection

/-! # Continuity of the normalized reflection on a neighborhood of the diagonal -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set Filter
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] [DecidableEq I]
    (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
variable {X : Type} (v : X → I → D) (same : ∀ x y, (B.hermitian d).h (v x) (v x) = (B.hermitian d).h (v y) (v y))
variable [TopologicalSpace X] [ContinuousStar D] [CompleteSpace D]

omit [DecidableEq I] [CompleteSpace D] in
theorem denom_ct (cv : Continuous v) : Continuous (fun p : X × X => denom B d v p.1 p.2) :=
  form_ct B d (cv.comp continuous_fst) ((cv.comp continuous_fst).add (cv.comp continuous_snd))

omit [DecidableEq I] in
theorem denom_open (cv : Continuous v) :
    IsOpen {p : X × X | IsUnit (denom B d v p.1 p.2)} :=
  Units.isOpen.preimage (denom_ct B d v cv)

theorem swing_ct (cv : Continuous v) {p : X × X} (h : IsUnit (denom B d v p.1 p.2)) :
    ContinuousAt (fun q : X × X => swing B d v same q.1 q.2) p := by
  apply (LocalIsometry.inducing B d).continuousAt_iff.mpr
  apply continuousAt_pi.mpr
  intro w
  have inv : ContinuousAt Ring.inverse (denom B d v p.1 p.2) := by
    obtain ⟨u,e⟩ := h
    rw [← e]
    exact NormedRing.inverse_continuousAt u
  have ci : ContinuousAt (fun q : X × X => Ring.inverse (denom B d v q.1 q.2)) p :=
    inv.comp (f := fun q : X × X => denom B d v q.1 q.2) (denom_ct B d v cv).continuousAt
  have cw : Continuous (fun q : X × X => v q.1 + v q.2) :=
    (cv.comp continuous_fst).add (cv.comp continuous_snd)
  have ch := form_ct B d (continuous_const (y := w)) cw
  apply ((continuousAt_const (y := w)).sub ((ch.continuousAt.mul ci).smul cw.continuousAt)).congr_of_eventuallyEq
  filter_upwards [(denom_open B d v cv).mem_nhds (x := p) h] with q hq
  exact swing_apply B d v same hq w

theorem turn_ct (cv : Continuous v) {p : X × X} (h : IsUnit (denom B d v p.1 p.2))
    (e : IsUnit (denom B d v p.1 p.1)) :
    ContinuousAt (fun q : X × X => turn B d v same q.1 q.2) p := by
  have a : ContinuousAt (fun q : X × X => swing B d v same q.1 q.1) p :=
    (swing_ct B d v same cv (p := (p.1,p.1)) e).comp
      (f := fun q : X × X => (q.1,q.1)) (continuous_fst.prodMk continuous_fst).continuousAt
  exact (swing_ct B d v same cv h).mul a.inv

end
end ACSP.Arithmetic.RealIsometries
