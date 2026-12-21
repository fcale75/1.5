import ACSP.LocalAxisAction

/-! # Integral matrices for the last coordinate -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {Y : AmbientPlane B d M}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace AmbientPlane.LocalActions
open Module
variable (Q : Y.LocalActions)

def integral (v : Pl) (g : M.G v) : Prop :=
  ∀ i j, integralCoefficients B v ((Q.model v g).val (Pi.basisFun (B.completed v) (Fin 3) i) j)

def standard : Prop :=
  ∀ᶠ v in cofinite, ∀ g, g ∈ M.K v ↔ Q.integral v g ∧ Q.integral v g⁻¹

end AmbientPlane.LocalActions

namespace LocalAlgebras
open Module
variable (J : LocalAlgebras B P) (Q : Y.LocalActions)

theorem integral_zero (v : Pl) : integralCoefficients B v 0 :=
  ⟨(v.adicCompletionIntegers F).zero_mem,(v.adicCompletionIntegers F).zero_mem,
    (v.adicCompletionIntegers F).zero_mem,(v.adicCompletionIntegers F).zero_mem⟩

theorem integral_one (v : Pl) : integralCoefficients B v 1 :=
  ⟨(v.adicCompletionIntegers F).one_mem,(v.adicCompletionIntegers F).zero_mem,
    (v.adicCompletionIntegers F).zero_mem,(v.adicCompletionIntegers F).zero_mem⟩

theorem integral_axis (v : Pl) (g : (P.norms.n v).ker)
    (h : integralCoefficients B v (J.model v g.val).inv) : Q.integral v (J.localAxis Q v g) := by
  intro i j
  rw [J.localAxis_apply,axis_apply]
  have hi : integralCoefficients B v (star (J.unitaryAt v g).val) := by
    rw [← J.unitaryAt_units] at h
    exact h
  by_cases e : i = j
  · subst j
    rw [Pi.basisFun_apply,Pi.single_eq_same,one_mul]
    split
    · exact hi
    exact integral_one _
  rw [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm e),zero_mul,ite_self]
  exact integral_zero _

theorem preserves (h : Q.standard) :
    ∀ᶠ v in cofinite, ∀ g : (P.norms.n v).ker, g.val ∈ L.K v → J.localAxis Q v g ∈ M.K v := by
  filter_upwards [h,J.order] with v hv ord
  intro g hg
  rw [hv,← map_inv]
  exact ⟨J.integral_axis Q v g ((ord _).mp hg).2,
    J.integral_axis Q v g⁻¹ ((ord _).mp ((L.K v).inv_mem hg)).2⟩

def axis (h : Q.standard) : LocalGroups.Axis P.norms M where
  a := J.localAxis Q
  inj := J.localAxis_injective Q
  ct := J.localAxis_continuous Q
  integral := J.preserves Q h

end LocalAlgebras
end
end ACSP.Arithmetic
