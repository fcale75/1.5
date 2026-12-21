import ACSP.ParityMatrix

/-!
# The compact group at the place above two

In the split case take the inverse image of the identity under
reduction of the quaternion units. In the division case conjugation
by any unit induces the identity on the residue field.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

structure ReductionAtTwo (B : QuaternionModel F D) (r : Pl) where
  K : Type
  [groupK : Group K]
  [topK : TopologicalSpace K]
  [compact : CompactSpace K]
  E : Type
  [groupE : Group E]
  q : K →* (B.completed r)ˣ
  cont : Continuous q
  norm : ∀ g, FiniteQuaternions.norm B r (q g) = 1
  p : K →* E
  onto : Function.Surjective p
  lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1)
  dual : ∀ l : E, IsConj ((l ^ (2^r.asIdeal.inertiaDeg ℤ : ℕ))^2) ((l⁻¹)^2)

attribute [instance] ReductionAtTwo.groupK ReductionAtTwo.topK ReductionAtTwo.compact
  ReductionAtTwo.groupE

namespace ReductionAtTwo
variable (R : ReductionAtTwo B r) (J : LocalAlgebras B P)

def normalizes (b : (Dᵣ)ˣ) : Prop :=
  ∃ u : R.K ≃* R.K, (∀ g, R.q (u g) = b * R.q g * b⁻¹) ∧ ∀ g, R.p (u g) = R.p g

def neighborhood (x : Dᵣ) : Prop :=
  ∀ᶠ b in 𝓝 x, ∀ z : (Dᵣ)ˣ, z.val = b → R.normalizes z

def localInclusion : R.K →* L.G r :=
  (J.model r).symm.toMulEquiv.toMonoidHom.comp R.q

theorem norm_one (g : R.K) : P.norms.n r (R.localInclusion J g) = 1 := by
  apply Units.ext
  apply (algebraMap Kᵣ Dᵣ).injective
  rw [J.norm]
  change (J.model r ((J.model r).symm (R.q g))).val *
    star (J.model r ((J.model r).symm (R.q g))).val = _
  rw [ContinuousMulEquiv.apply_symm_apply,← FiniteQuaternions.scalar,R.norm]

def incl : R.K →* P.norms.ν.ker :=
  P.norms.single (R.localInclusion J) (R.norm_one J)

theorem continuous : Continuous (R.incl J) :=
  P.norms.continuous_single _ _ ((J.model r).symm.continuous.comp R.cont)

theorem twist_local (β : Dˣ) (g : R.K) :
    (twistBy J β (R.incl J g)).val =
      (L.factor r).incl (J.rational r β * R.localInclusion J g * (J.rational r β)⁻¹) :=
  (L.factor r).conjugate_incl (J.points.diagonal β) (R.localInclusion J g)

def action (β : Dˣ)
    (h : R.normalizes (Units.map (B.toLocal (algebraMap F Kᵣ)).toMonoidHom β)) :
    Balls.LocalAction (R.incl J) R.p J.points.normOne.range (twistBy J β) (r.asIdeal.inertiaDeg ℤ) where
  ct := twistBy_continuous J β
  rat := twistBy_rational J r β
  u := h.choose
  comm g := by
    apply Subtype.ext
    rw [R.twist_local]
    apply congrArg (L.factor r).incl
    apply (J.model r).injective
    have eq (a : R.K) : J.model r (R.localInclusion J a) = R.q a :=
      (J.model r).apply_symm_apply _
    rw [map_mul,map_mul,map_inv,eq,eq,J.rational_apply]
    exact (h.choose_spec.1 g).symm
  w := MulEquiv.refl _
  red := h.choose_spec.2
  conj := R.dual

end ReductionAtTwo

end FiniteIsometries
end
end ACSP.Arithmetic

