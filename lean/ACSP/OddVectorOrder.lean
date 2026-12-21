import ACSP.OneAxisInversion
import ACSP.OddStandardInputs

/-! # Odd ramification and the congruence orbits of a positive vector -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries


set_option maxHeartbeats 2400000 in
theorem odd_vector_order
    (r : RamifiedPrime B)
    (ambient : ∀ v, OpenOrbitAway (FiniteIsometries.diagonal B (sig.diagonal m)) v
      (B.vectorFixer (sig.diagonal m) (Sum.inl 1)))
    (plane : ∀ v, OpenOrbitAway (FiniteIsometries.diagonal B (sig.diagonal m ∘ Sum.inl)) v
      (B.vectorFixer (sig.diagonal m ∘ Sum.inl) 1))
    (P : Picard.Correspondences F)
    (surface : Picard.SurfaceVanishingFor B.a σ P (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have pFinite (v) := (vector_abelian B (sig.diagonal m ∘ Sum.inl) norm
    (i := 0) (j := 1) neg pos v (plane v)).orbits
  have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
    unbounded_of_eventual B ⟨0,fun _ _ _ _ y => pFinite y.prime⟩
  obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
  have aFinite := (vector_abelian B (sig.diagonal m) norm
    (i := Sum.inl 0) (j := Sum.inl 1) neg pos x.prime (ambient x.prime)).orbits
  exact odd_orbit_order sig dim hd r x (pFinite r.v) split surface.full.fixed ι forms U cp aFinite pr

end
end ACSP.Arithmetic

