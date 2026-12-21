import ACSP.FrameCurves

/-!
# Approximation for an isotropic ternary unitary group at a split place

The adelic closure contains both unipotent subgroups supported at this
one place. This suffices even if other places are inert.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Matrix QuasiSplit Depth Hermitian.Form
open scoped Matrix
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} (z : B.PlaneFrame d)
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))} {p : ℕ} [Fact p.Prime]
local notation "E" => QuadraticAlgebra F B.a 0
local notation "H" => B.hermitian d
local notation "ι" => B.quad.toRingHom
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

namespace WittFrame
variable {z} (W : WittFrame z)

set_option maxHeartbeats 1000000 in
include W in
theorem special (T : IsometryFactors B d M) (std : T.standard) (x : Place B ℚ_[p]) :
    (x.subgroup z).map ((T.actions std).chart x).place.factor.incl ≤
      adelic (T.diagonal std) (specialGroup z) := by
  let j := ((T.actions std).chart x).place.factor.incl.comp (x.frameInclusion z)
  let S := (adelic (T.diagonal std) (specialGroup z)).comap j
  have ct : Continuous j :=
    ((T.actions std).chart x).place.inc.comp (x.frame_embedding z).continuous
  have cl : IsClosed (S : Set (Matrix.SpecialLinearGroup (Fin 3) ℚ_[p])) :=
    (Subgroup.isClosed_topologicalClosure _).preimage ct
  have dense : DenseRange (fun t : F => x.firstEmbedding (algebraMap F E t)) := by
    apply DenseRange.of_comp (g := fun a : ℚ => (a : F))
    simpa only [Function.comp_def,map_ratCast] using Padic.denseRange_ratCast p
  let J : E := ⟨0,1⟩
  have nj : J ≠ 0 := by
    intro eq
    exact one_ne_zero (α := F) (congrArg QuadraticAlgebra.im eq)
  have hj : star J = -J := by ext <;> simp [J]
  rintro _ ⟨g,hg,rfl⟩
  rw [← x.frame_range] at hg
  obtain ⟨Y,rfl⟩ := hg
  exact all_conjugates x.firstEmbedding (fixed_scalar B) dense W.nc nj hj W.A S cl
    (fun b y u hu => W.at_place b y u hu T std x) Y

end WittFrame
end
end ACSP.Arithmetic
