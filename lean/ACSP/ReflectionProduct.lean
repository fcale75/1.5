import ACSP.ExternalProduct
import ACSP.CurveFirstPoints
import ACSP.ReflectionEvaluation

/-!
# The space of reflection-fixed classes

Translations in the first coordinate commute with the reflection.
Use its fixed space for the translated sections and the value of
the reflection as evaluation at the origin.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y X : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup X]
    {V : Inversion.Cover k} {v : OddPlace F}

namespace Operators
variable (H : Operators A S i)

def invariantSpace : Submodule k Z :=
  ((A.classes H.pointAt).toLinearMap - LinearMap.id).ker

theorem invariant_iff (z : Z) :
    z ∈ H.invariantSpace ↔ A.classes H.pointAt z = z :=
  (LinearMap.mem_ker.trans sub_eq_zero)

theorem shift_stable (v : OddPlace F) (a : FieldAt v) (z : Z) :
    H.u v (ReflectionRoot.shift i a) z ∈ H.invariantSpace ↔ z ∈ H.invariantSpace := by
  rw [H.invariant_iff,H.invariant_iff,H.cov]
  change H.u v (Sp.act ((S.place v).factor.proj (reflection B d i))
    (ReflectionRoot.shift i a)) (A.classes H.pointAt z) = _ ↔ _
  rw [shift_fixed, (H.u v (ReflectionRoot.shift i a)).injective.eq_iff]

def shiftOnInvariants (v : OddPlace F) (a : FieldAt v) :
    H.invariantSpace ≃ₗ[k] H.invariantSpace :=
  (H.u v (ReflectionRoot.shift i a)).ofSubmodules _ _ (by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (H.shift_stable v a x).mpr hx
    · intro hz
      obtain ⟨x,rfl⟩ := (H.u v (ReflectionRoot.shift i a)).surjective z
      exact ⟨x,(H.shift_stable v a x).mp hz,rfl⟩)

def atOrigin : H.invariantSpace →ₗ[k] k :=
  (A.value H.pointAt.val).comp H.invariantSpace.subtype

theorem involution :
    Function.Involutive (A.middle H.pointAt).toLinearMap := by
  have inv : H.pointAt⁻¹ = H.pointAt := Subtype.ext (point_inv B d i)
  intro x
  change (A.middle H.pointAt * A.middle H.pointAt) x = x
  have e : H.pointAt * H.pointAt = 1 := by
    conv_lhs => lhs; rw [← inv]
    exact inv_mul_cancel _
  rw [← map_mul,e,map_one]
  rfl

theorem ideal_involution (V : Inversion.Cover k) : Function.Involutive V.onIdeal := by
  intro m
  obtain ⟨w,rfl⟩ := V.B₀.mkQ_surjective m
  change V.B₀.mkQ (V.onZ (V.onZ w)) = V.B₀.mkQ w
  exact congrArg V.B₀.mkQ (Subtype.ext (V.inv 1 w.val))

open ReflectionEvaluation
variable [CharP k 2]

/-- Compare reflection values on the two factors. The map uses just
the line of the inversion class, since its reflection value is one. -/
theorem external (Q : V.Square) {first : Submodule k Z}
    (D₁ : Sections (k := k) v X Y H.invariantSpace)
    (origin : D₁.zero = H.atOrigin)
    (translate : D₁.shift = H.shiftOnInvariants v)
    (integral : ∀ y, (D₁.inc y).val ∈ first) :
    Nonempty (ExternalProduct H D₁ Q (pair k) (swap k) first) := by
  let f := ReflectionEvaluation.compare E (A.middle H.pointAt).toLinearMap
    (involution H) (A.rigid H.pointAt)
  let g := ReflectionEvaluation.compare Q.seq V.onIdeal (ideal_involution V)
    (V.rigid Q.localSection Q.unit)
  refine ⟨⟨g.classes.smulRight H.invariantSpace.subtype,f,g,fun _ => rfl,?_,?_,?_,?_⟩⟩
  · intro z u
    have e : f.classes u.val = D₁.zero u := by
      rw [origin]
      exact ReflectionEvaluation.computes E _ (involution H) (A.rigid H.pointAt)
        (A.on_fixed ((H.invariant_iff _).mp u.property))
    change f.classes (g.classes z • u.val) = _
    rw [map_smul,e,smul_eq_mul,smul_eq_mul,mul_comm]
  · intro m u
    have e : g.classes (Q.seq.π (V.onIdeal m)) = g.classes (Q.seq.π m) :=
      ReflectionEvaluation.invariant _ _ _ _ m
    change A.classes H.pointAt (g.classes (Q.seq.π m) • u.val) =
      g.classes (Q.seq.π (V.onIdeal m)) • u.val
    rw [map_smul,(H.invariant_iff _).mp u.property,e]
  · intro a z u
    change H.u v (ReflectionRoot.shift i a) (g.classes z • u.val) =
      g.classes z • (D₁.shift a u).val
    rw [map_smul,translate]
    rfl
  · intro z y
    exact first.smul_mem (g.classes z) (integral y)

end Operators
end HamiltonSplit
end
end ACSP.Arithmetic
