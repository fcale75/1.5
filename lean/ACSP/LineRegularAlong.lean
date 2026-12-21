import ACSP.OddProductZero
import ACSP.FirstBundleFree

/-! # Restricting regular functions to points of a factor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] [AddCommGroup P]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (r : P → X)
    (R : LocalFunctions k P)
set_option maxHeartbeats 1100000

/-- Regular functions near r(x), evaluated along r, are regular near x.
    The value condition says that a - f(y) vanishes at r(y). -/
def RegularAlong : Prop :=
  ∀ (x : P) (U : X.Opens), r x ∈ U → ∀ (a : Γ(X,U)) (f : P → k),
    (∀ y, r y ∈ U → r y ∉ X.basicOpen (a - scalars q U (f y))) → f ∈ R.ring x

variable {q r R} {L : X.Modules} {U : X.Opens}
    (reg : RegularAlong q r R)
    (ev : P → Sections q L U →ₗ[k] k)
    (test : ∀ x t, ev x t = 0 ↔ ¬ GeneratesNear L (r x) t)

include reg test in
theorem regular_ratio (s t : Sections q L U) (x : P) (ht : ev x t ≠ 0) :
    (fun y => ev y s / ev y t) ∈ R.ring x := by
  have g : GeneratesNear L (r x) t := by simpa only [test,ne_eq,not_not] using ht
  obtain ⟨V,h,hx,gen⟩ := g
  let v := restrict q L h t
  have frame : LocalFrameMap.FrameOn L V v := by
    intro W b
    unfold LocalFrameMap.res v restrict
    simp only [LinearMap.coe_mk,AddHom.coe_mk,SectionProduct.restrict_twice]
    exact gen W b
  obtain ⟨a,ha⟩ := (gen V le_rfl).2 (restrict q L h s)
  change a • v = restrict q L h s at ha
  apply reg x V hx a
  intro y hy
  have nz : ev y t ≠ 0 := by
    intro h0
    exact (test y t).mp h0 ⟨V,h,hy,gen⟩
  let c := ev y s / ev y t
  have hz : ev y (s - c • t) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ _ nz).symm
  have bad := (test y _).mp hz
  have b : ¬ GeneratesNear L (r y) (restrict q L h (s - c • t)) :=
    fun w => bad ((generates_restrict h _ hy _).mp w)
  rw [map_sub,map_smul,← ha] at b
  change ¬ GeneratesNear L (r y) (a • v - scalars q V c • v) at b
  rw [← sub_smul,generates_basic frame] at b
  exact b

end
end ACSP.Inversion.ProjectivePair.Cech
