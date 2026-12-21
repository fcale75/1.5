import ACSP.HamiltonOperators
import ACSP.ThetaScalar

/-! # Inversion and the action of the initial arithmetic subgroup -/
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
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


def inversion (B : QuaternionModel F D) (d : I → Fˣ) : (B.hermitian d).group := by
  refine ⟨LinearEquiv.neg D,?_⟩
  intro x y
  change (B.hermitian d).h (-x) (-y) = _
  rw [← neg_one_smul D x,← neg_one_smul D y,Form.mul,Form.mul_right,star_neg,star_one,
    neg_one_mul,mul_neg_one,neg_neg]

omit [NumberField F] [CharZero D] [DecidableEq I] in
theorem inversion_central (g : (B.hermitian d).group) : Commute g (inversion B d) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact map_neg g.val x

namespace Operators
variable (H : Operators A S i)

theorem stable (g : A.Δ) (h : (ρ) g.val ∈ S.box.level) :
    ∀ z ∈ H.initial, A.classes g z ∈ H.initial := by
  intro z hz v n hn
  let a := (S.place v).factor.proj ((ρ) g.val)
  have integral : ∀ j l, a.val j l ∈ ringAt v := by
    have y : (ρ) g.val v.val ∈ S.localLevel v.val := h v.val
    rw [S.at_odd] at y
    exact y
  have e := H.cov v g (act a⁻¹ n) z
  change A.classes g (H.u v (act a⁻¹ n) z) = H.u v (act a (act a⁻¹ n)) (A.classes g z) at e
  rw [← act_mul,mul_inv_cancel,act_one,hz v _ (lattice_inv integral n hn)] at e
  exact e.symm

structure Initial (H : Operators A S i) where
  coefficients : IrreducibleOperators k H.initial
  commute : ∀ (g : A.Δ) (h : (ρ) g.val ∈ S.box.level) T, T ∈ coefficients.operators →
    Commute ((A.classes g).toLinearMap.restrict (H.stable g h)) T
  minus : inversion B d ∈ A.Δ
  cover : Cover k
  square : cover.Square
  pull : Pull square.seq E cover.onIdeal (A.middle ⟨inversion B d,minus⟩).toLinearMap
  mem : ∀ x, pull.classes x ∈ H.initial

variable {H} [CharP k 2] [IsAlgClosed k]

theorem Initial.trivial (J : Initial H) (g : A.Δ) (h : (ρ) g.val ∈ S.box.level) :
    ∀ z ∈ H.initial, A.classes g z = z :=
  A.trivial_of_square H.initial J.coefficients (H.stable g h) (J.commute g h)
    (s := ⟨inversion B d,J.minus⟩) (Subtype.ext (inversion_central g.val))
    J.square J.pull J.mem

end Operators
end HamiltonSplit
end
end ACSP.Arithmetic
