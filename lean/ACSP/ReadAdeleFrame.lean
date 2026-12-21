import ACSP.BlockCoordinates

/-!
# Recovering the unitary matrix from the quaternionic action

Extend the two rational linear formulas to the adeles. They are
mutually inverse on the rational points with the places over t
removed. The same formulas apply to the inverse matrix.
-/
namespace ACSP.Picard.Sim.Away
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
open Arithmetic AmbientPlane.LocalActions Shear
open scoped Matrix NumberField.AdeleRing
noncomputable section
attribute [local instance] hausdorff disconnected_space
variable {F : Type} [Field F] [NumberField F]
local notation "A" => 𝔸ᶠ[F]
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} (z : B.PlaneFrame d)
local notation "E" => QuadraticAlgebra F B.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

def readFrame (a : Entry → 𝔸ᶠ[F]) : 𝔸ᶠ[ℚ]ˣ × (Bool → Position → 𝔸ᶠ[F]) :=
  (1,fun b => extend (forward z) (fun i => a (b,i)))

def recoverFrame (x : Space F) (p : Entry) : 𝔸ᶠ[F] :=
  extend (backward z) (readBlock x.2 p.1) p.2

theorem readFrame_ct : Continuous (readFrame z) :=
  continuous_const.prodMk (continuous_pi fun b =>
    (extend_ct (forward z)).comp (continuous_pi fun i => continuous_apply (b,i)))

theorem recoverFrame_ct : Continuous (recoverFrame z) :=
  continuous_pi fun p => (continuous_apply p.2).comp
    ((extend_ct (backward z)).comp ((continuous_apply p.1).comp
      (readBlock_closed.continuous.comp continuous_snd)))

def rowValues (t : ℕ) (y : specialGroup z) (p : Entry) : 𝔸ᶠ[F] :=
  awayValue t (coefficients B d (oriented y.val p.1) p.2)
    (coefficients B d (oriented 1 p.1) p.2)

omit [NumberField F] in
theorem orient (y : specialGroup z) (b : Bool) :
    (frameInclusion z (oriented y b)).2 = oriented (frameInclusion z y).2 b := by
  cases b
  · rfl
  change (frameInclusion z y⁻¹).2 = _
  rw [map_inv]
  rfl

omit [NumberField F] in
theorem linear_forward (y : specialGroup z) (b : Bool) :
    forward z (coefficients B d (oriented y.val b)) =
      positions B (oriented (frameInclusion z y).2 b) := by
  rw [← orient,← forward_on_group]
  cases b <;> rfl

omit [NumberField F] in
theorem linear_backward (y : specialGroup z) (b : Bool) :
    backward z (positions B (oriented (frameInclusion z y).2 b)) =
      coefficients B d (oriented y.val b) := by
  rw [← orient,backward_on_group]
  cases b <;> rfl

theorem readFrame_rows (t : ℕ) (y : specialGroup z) :
    readFrame z (rowValues z t y) = record (points t B.a (frameInclusion z y)) := by
  have unit : (frameInclusion z y).1 = 1 := by
    obtain ⟨_,eq,_⟩ := inFrame_columns (B.hermitian d) B.quad.toRingHom z.vectors
      (z.basis (B.first_norm d) (by simp)) (basis_vectors z) y
    exact congrArg Prod.fst eq
  refine Prod.ext ?_ (funext fun b => funext fun p => ?_)
  · change (1 : 𝔸ᶠ[ℚ]ˣ) = scalar ℚ t (frameInclusion z y).1
    rw [unit,map_one]
  change extend (forward z) (fun i => awayValue t (coefficients B d (oriented y.val b) i)
    (coefficients B d (oriented 1 b) i)) p =
      readBlock (blocks t B.a (frameInclusion z y).2) b p
  have e := linear_forward z 1 b
  rw [map_one,Prod.snd_one,Subgroup.coe_one] at e
  rw [extend_outside,linear_forward,e,record_points]
  have o : oriented (1 : GL (Fin 3) E) b = 1 := by simp [oriented]
  rw [o]

theorem recoverFrame_rows (t : ℕ) (y : specialGroup z) :
    recoverFrame z (points t B.a (frameInclusion z y)) = rowValues z t y := by
  funext ⟨b,i⟩
  change extend (backward z) (readBlock (blocks t B.a (frameInclusion z y).2) b) i = _
  have e := linear_backward z 1 b
  have o : oriented (1 : GL (Fin 3) E) b = 1 := by simp [oriented]
  rw [map_one,Prod.snd_one,Subgroup.coe_one,o] at e
  rw [show readBlock (blocks t B.a (frameInclusion z y).2) b = _ from
    funext (record_points B t (frameInclusion z y).2 b),extend_outside,linear_backward,e]
  rfl

end
end ACSP.Picard.Sim.Away
