import ACSP.AffineSupportedLevels

/-! # Replacing the omitted component by the identity

A point over the finite adeles is cut out by polynomial equations.
They hold on the patched coordinates since they hold at each place. -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Filter Topology
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  Picard.Sim.Away.hausdorff Picard.Sim.Away.disconnected
variable {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
  (d : I → Fˣ) (a b : F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]
local notation "GA" => herm a b d 𝔸ᶠ[F]
local notation "QF" => ScalarPoints.diagonal a b (RingHom.id F) d
local notation "coord" => entries (R := 𝔸ᶠ[F]) a b d
namespace Affine
set_option maxHeartbeats 1800000

open MvPolynomial
variable (v : HeightOneSpectrum (𝓞 F))

theorem remove_component (g : (GA).group) :
    ∃ y : (GA).group, y⁻¹*g ∈ supported d a b v ∧ ∀ l, coord y l v = coord 1 l v := by
  classical
  let z := fun l => outside v * (coord g l - coord 1 l) + coord 1 l
  have ev (w : Pl) (l : Vars I) : z l w = coord (if w = v then 1 else g) l w := by
    change (if w = v then 0 else 1) * (coord g l w - coord 1 l w) + coord 1 l w = _
    by_cases e : w = v <;> simp [e]
  have van (k : Eqs I) : aeval z (equations a b d k) = 0 := by
    apply FiniteAdeleRing.ext
    intro w
    let φ := (component w).comp (aeval z)
    have zz : ∀ j, φ (equations a b d j) = 0 := by
      apply (solutions a b d φ).mpr
      let x := if w = v then (1 : (GA).group) else g
      refine ⟨ScalarPoints.push a b d _ _ (component w).toRingHom (component w).comp_algebraMap x,?_⟩
      intro l
      rw [entries_push]
      change component w (aeval z (X l)) = _
      rw [aeval_X]
      exact ev w l
    exact zz k
  obtain ⟨y,hy⟩ := (solutions a b d (aeval z)).mp van
  have co (l) (w : Pl) : coord y l w = z l w :=
    congrArg (fun x : A => x w) ((hy l).symm.trans (aeval_X _ _))
  refine ⟨y,(supported_difference d a b v y g).mpr ?_,?_⟩
  · intro l w ne
    rw [co,ev,ite_eq_right ne]
  intro l
  rw [co,ev,ite_eq_left rfl]

def integralBall : Set (GA).group :=
  {g | ∀ l, coord g l - coord 1 l ∈ FiniteIdeles.integral F}

theorem integralBall_compact :
    letI := TopologicalSpace.induced (coord) inferInstance
    IsCompact (integralBall d a b) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  let T := Set.univ.pi (fun _ : Vars I => (FiniteIdeles.integral F : Set A))
  have cp : IsCompact T := isCompact_univ_pi fun _ => FiniteIdeles.compact_integral F
  let f := fun x : Vars I → A => x + coord 1
  have eq : integralBall d a b = (coord) ⁻¹' (f '' T) := by
    ext g
    constructor
    · intro hg
      exact ⟨coord g - coord 1,fun l _ => hg l,sub_add_cancel _ _⟩
    rintro ⟨x,hx,e⟩ l
    change coord g l - coord 1 l ∈ _
    rw [← e]
    change x l + coord 1 l - coord 1 l ∈ _
    rw [add_sub_cancel_right]
    exact hx l trivial
  rw [eq]
  exact (coordinates_closed d a b).isCompact_preimage
    (cp.image (show Continuous f from continuous_id.add continuous_const))

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
