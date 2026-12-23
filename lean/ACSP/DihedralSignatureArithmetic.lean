import ACSP.DihedralTraceAway
import ACSP.DihedralPullAction

/-! # Density and perfectness in the given coordinates -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Hermitian.QuaternionModel Module Kernel Topology Sp
open NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D V : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a) (norm : B.NormTheorem) {m : ℕ} (dim : 3 + m = finrank D V)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => isometryDiagonal sig norm dim


theorem signature_arithmetic [IsTotallyReal F] (defi : B.definite) :
    DenseRange (δ) ∧ Group.IsPerfect H.group := by
  have := FiniteIsometries.signature_perfect B defi sig m
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have full := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  exact ⟨change_dense (FiniteIsometries.diagonal B (sig.diagonal m))
      (sig.coordinates norm dim).symm full.dense,
    Group.IsPerfect.ofSurjective (f := (sig.coordinates norm dim).toMonoidHom)
      (sig.coordinates norm dim).surjective⟩

end
end ACSP.Arithmetic.Dihedral
