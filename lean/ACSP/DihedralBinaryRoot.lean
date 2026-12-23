import ACSP.DihedralBinaryConjugate
import ACSP.DihedralRootRestriction
import ACSP.OddIsometryForm
import ACSP.IndefiniteStrong

/-! # Detection on the fixed subgroup of signature (1,1) -/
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
local notation "d₀" => sig.diagonal m ∘ binaryIndices m
local notation "S" => FiniteIsometries.factors B (binaryWeights sig m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "Q" => IsometryFactors.relabel (T) (binaryIndices m)
local notation "s₀" => FiniteIsometries.standard B (binaryWeights sig m)
local notation "t₀" => FiniteIsometries.standard B (sig.diagonal m)
local notation "t₁" => IsometryFactors.relabel_standard (T) (binaryIndices m) (t₀)

omit [CharZero D] in
set_option maxHeartbeats 1100000 in
theorem binary_diagonal (g : (B.hermitian (binaryWeights sig m)).group) :
    ((S).inclusion (Q) (s₀) (t₁)).hom (FiniteIsometries.diagonal B (binaryWeights sig m) g) =
      (δ) (binaryEmbedding sig norm dim g) := by
  rw [FiniteIsometries.diagonal,IsometryFactors.diagonal_block]
  let b := B.block (d₀) g
  let r := B.reindex (sig.diagonal m) (binaryIndices m)
  have eq := (T).relabel_diagonal (binaryIndices m) (t₀) (r.symm b)
  change (Q).diagonal (t₁) (r (r.symm b)) = _ at eq
  rw [MulEquiv.apply_symm_apply] at eq
  change (Q).diagonal (t₁) b = (T).diagonal (t₀) ((sig.coordinates norm dim).symm
    (sig.coordinates norm dim (r.symm b)))
  rw [MulEquiv.symm_apply_apply]
  exact eq

variable {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])

set_option maxHeartbeats 1600000 in
theorem binary_plane (away : TrivialAway (δ) x.prime) :
    PlaneIn (δ) (δ) (MonoidHom.id (L).H) (binaryEmbedding sig norm dim).range := by
  have neg : σ (binaryWeights sig m 0).val < 0 := by
    simp only [binaryWeights,Function.comp_apply,binary_zero]
    exact sig.2.1
  have pos : 0 < σ (binaryWeights sig m 1).val := by
    simp only [binaryWeights,Function.comp_apply,binary_one]
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have full := FiniteIsometries.strong_indefinite (d := binaryWeights sig m)
    (i := 0) (j := 1) norm neg pos
  have := Sp.perfect (I := Fin 2 ⊕ Fin (m+1)) (P := ℚ_[t])
  let v := (Q).splitPlace x
  let w := (S).splitPlace x
  let i := (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin (m+1))
  have hi := x.longRoot_pair (d₀) i
  have hi' := x.longRoot_pair (binaryWeights sig m) 0
  exact PlaneIn.of_subgroup full.dense ((S).inclusion (Q) (s₀) (t₁)).continuous
    (binary_diagonal sig norm dim) (fun y => ⟨y,rfl⟩) v.factor v.inc v.pr
    (TrivialAway.chart v away) _ hi.continuous (longRootRestriction _ _ i _ hi)
    (w.factor.incl.comp (x.longRoot (binaryWeights sig m) 0)) (w.inc.comp hi'.continuous)
    ((S).block_root (Q) x (s₀) (t₁) 0)

end
end ACSP.Arithmetic.Dihedral
