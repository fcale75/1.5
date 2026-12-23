import ACSP.DihedralFiniteGeometry
import ACSP.DihedralQuotient
import ACSP.OddIsometryForm
import ACSP.DihedralCommutator

/-! # Infinite dihedral quotient from the affine actions and summand sign

Use the rational isometry group in the original space throughout.
Neither the odd ramification hypothesis over F nor Theorem B is needed
for this implication.
-/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Hermitian.QuaternionModel Module Kernel Topology
open NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] [CharZero D] [AddCommGroup W] [Module D W]
    [FiniteDimensional D W]
    {B : QuaternionModel F D} {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F}
    (sig : Signature H σ e a) (hd : B.definite) {m : ℕ} (dim : 3 + m = finrank D W)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => FiniteIsometries.diagonal B (sig.diagonal m)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
local notation "ρ" => isometryDiagonal sig law dim

set_option maxHeartbeats 1600000 in
theorem infinite_of_actions (r : ℕ) [Fact r.Prime] [Fact (2 < r)]
    (k : Type) [Field k] [CharP k r] (U : OpenSubgroup (L).H)
    (cp : IsCompact (U : Set (L).H)) {κ : (p (ρ) U).ker →* ℤˣ}
    (lc : IsLocallyConstant κ)
    (inv : ∀ (g : GroupOf (ρ) U) (c : (p (ρ) U).ker), κ (g • c) = κ c)
    (summand : SummandSign H (ρ) U σ κ) (actions : ActionsOnDisjoint H (ρ) U σ κ k) :
    Infinite (congruence (ρ) U cp).ker ∧
      ∃ q : (congruence (ρ) U cp).ker →* Target r, Continuous q ∧ Function.Surjective q ∧
        ∀ c, (q c).right = κ (kernelEquiv (ρ) U cp c) := by
  obtain ⟨S,T,ds,dt,ps,pt,_,sep⟩ := disjoint_lines B hd sig (by omega)
  have ls := line_space (by omega) ps ds
  have lt := line_space (by omega) pt dt
  obtain ⟨d⟩ := actions S T ls lt sep
  let pair := d.pair (summand S ls) (summand T lt)
  have := FiniteIsometries.signature_perfect B hd sig m
  have : Group.IsPerfect H.group := Group.IsPerfect.ofSurjective
    (f := (sig.coordinates law dim).toMonoidHom) (sig.coordinates law dim).surjective
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) law neg pos
  have dense' := change_dense (δ) (sig.coordinates law dim).symm dense.dense
  obtain ⟨onto,op,_⟩ := properties (ρ) U cp dense'
  have := compact_kernel (ρ) U cp
  have perf := dense_commutator_of_rational (rational_dense (ρ) (cosetAction (ρ) U))
  have small := FiniteIsometries.no_finite_images B (sig.diagonal m) law
  obtain ⟨q,ct,sur,sign⟩ := quotient_of_pair (p (ρ) U) onto op
    (fun f cl => small.trivial f cl) perf r lc inv pair
  let j := kernelEquiv (ρ) U cp
  have := infinite_target r
  exact ⟨Infinite.of_surjective (q ∘ j) (sur.comp j.surjective),
    q.comp j.toMulEquiv.toMonoidHom,ct.comp j.continuous,sur.comp j.surjective,
    fun c => sign (j c)⟩

end
end ACSP.Arithmetic.Dihedral
