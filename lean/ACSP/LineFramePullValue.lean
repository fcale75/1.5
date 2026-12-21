import ACSP.LineFramePull

/-! # Pulling a section back preserves its value in the pulled back frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (f : X ⟶ X) (σ : P → P) (h : ∀ x, r x ≫ f = r (σ x))

theorem ev_pull (x : P) (hx : origin (r (σ x)) ∈ U) (s : Γ(L,U)) :
    (B.pulled f σ h).ev x (preimage_mem f σ h x hx) (LocalFrameMap.pullSection f L U s) =
      B.ev (σ x) hx s := by
  let A := B.pulled f σ h
  let W := U ⊓ (B.frame (σ x)).dom
  let i : W ≤ U := inf_le_left
  let j : W ≤ (B.frame (σ x)).dom := inf_le_right
  have hw : origin (r (σ x)) ∈ W := ⟨hx,(B.frame (σ x)).mem⟩
  have m := preimage_mem f σ h x hw
  obtain ⟨a,ha,ea⟩ := B.expansion (σ x) hw i j s
  let i' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := fun _ hz => i hz
  let j' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ (B.frame (σ x)).dom := fun _ hz => j hz
  refine (A.ev_restrict x i' m (LocalFrameMap.pullSection f L U s)).symm.trans ?_
  rw [pull_restrict f i,ha,LocalFrameMap.pull_smul,← pull_restrict f j,A.ev_mul,
    value_preimage f σ h x hw,ea,A.ev_restrict x j']
  exact (congrArg (fun v => B.ev (σ x) hx s * v) (A.ev_basis x)).trans (mul_one _)

theorem pull_compatible : (B.pulled f σ h).Compatible (LocalFunctions.pullFrame B.coordinates σ) := by
  intro x
  obtain ⟨W,hx,t,ht,e⟩ := B.compatible_coordinates (σ x)
  refine ⟨_,preimage_mem f σ h x hx,_,inverseImage_frame f ht,fun y hy => ?_⟩
  have hm : origin (r (σ y)) ∈ W := by rw [← h y]; exact hy
  rw [B.ev_pull f σ h y hm]
  exact e (σ y) hm

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
