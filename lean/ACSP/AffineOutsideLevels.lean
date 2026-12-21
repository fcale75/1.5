import ACSP.AffineLevelExistence
import ACSP.IntegerColumnTopology

/-! # Congruences away from a finite place

The idempotent with a single zero component removes all restrictions
there. The remaining conditions test each entry of the matrix and its
inverse against the corresponding entry of the identity. -/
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

variable (v : HeightOneSpectrum (𝓞 F))

def outside (v : Pl) : A := by
  classical
  refine ⟨fun w => if w = v then 0 else 1,Eventually.of_forall fun w => ?_⟩
  change (if w = v then 0 else 1) ∈ w.adicCompletionIntegers F
  split
  · exact zero_mem _
  exact one_mem _

def levelOutside (n : ℕ+) : Set (GA).group :=
  {g | ∀ l, outside v * (algebraMap F A (n.val:F)⁻¹ * (coord g l - coord 1 l))
    ∈ FiniteIdeles.integral F}

omit [DecidableEq I] in
theorem levelOutside_iff (n : ℕ+) (g : (GA).group) :
    g ∈ levelOutside d a b v n ↔ ∀ l, ∀ w : Pl, w ≠ v →
      algebraMap F (w.adicCompletion F) (n.val:F)⁻¹ * (coord g l w - coord 1 l w)
        ∈ w.adicCompletionIntegers F := by
  classical
  have eq (w : Pl) (x : A) :
      (outside v * x) w = (if w = v then 0 else 1) * x w := rfl
  constructor
  · intro h l w ne
    have e := h l w
    rw [eq,ite_eq_right ne,one_mul] at e
    exact e
  intro h l w
  rw [eq]
  split
  · rw [zero_mul]; exact zero_mem _
  next ne => rw [one_mul]; exact h l w ne

theorem levelOutside_clopen (n : ℕ+) :
    letI := TopologicalSpace.induced (coord) inferInstance
    IsClopen (levelOutside d a b v n) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  have c : Continuous (coord) := (coordinates_closed d a b).continuous
  have cl : IsClopen (FiniteIdeles.integral F : Set A) :=
    ⟨(FiniteIdeles.compact_integral F).isClosed,FiniteIdeles.open_integral F⟩
  have eq : levelOutside d a b v n = ⋂ l : Vars I,
      {g | outside v * (algebraMap F A (n.val:F)⁻¹ * (coord g l - coord 1 l))
        ∈ FiniteIdeles.integral F} := by ext; rw [Set.mem_iInter]; rfl
  rw [eq]
  exact isClopen_iInter_of_finite fun l => cl.preimage
    (continuous_const.mul (continuous_const.mul (((continuous_apply l).comp c).sub continuous_const)))

def rationalLevel (n : ℕ+) : Set (QF).group :=
  {g | ∀ l, ∀ w : Pl, w ≠ v →
    algebraMap F (w.adicCompletion F) ((n.val:F)⁻¹ *
      (entries (R := F) a b d g l - entries (R := F) a b d 1 l))
        ∈ w.adicCompletionIntegers F}

theorem rationalLevel_eq (n : ℕ+) : rationalLevel d a b v n =
    mapToAdeles d a b ⁻¹' levelOutside d a b v n := by
  have e (g : (QF).group) (l : Vars I) (w : Pl) :
      coord (mapToAdeles d a b g) l w =
        algebraMap F (w.adicCompletion F) (entries (R := F) a b d g l) :=
    congrArg (fun x : A => x w) (entries_push a b d (Algebra.ofId F A) g l)
  ext g
  rw [Set.mem_preimage,levelOutside_iff,← map_one (mapToAdeles d a b)]
  simp only [rationalLevel,Set.mem_ofPred_eq,e,map_sub,map_mul]

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
