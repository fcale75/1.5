import ACSP.HamiltonConclusion
import ACSP.HamiltonProduct
import ACSP.IsometryFiniteImages

/-!
# Infinitude in Theorem A without a hypothesis after inversion

If the abelianization of the original kernel were finite, the action of
the finite adeles on it would be trivial. In that case the fixed vector
criterion at every odd place holds automatically. Applying the geometric
argument under this criterion contradicts finiteness.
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
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d


open Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    {S : Choices B d} {i : I}
local notation "δ" => FiniteIsometries.diagonal B d

structure HamiltonResult (S : Choices B d) (i : I) (ρ : R →* (L).H)
    (k : Type) [Field k] [CharP k 2] : Prop where
  infinite : ∀ (W : OpenSubgroup (L).H) (cw : IsCompact (W : Set (L).H)),
    Infinite (Ab (congruence ρ W cw).ker) ∧ Infinite (congruence ρ W cw).ker
  weil : S.fixedAtOdd i → Conclusion S i ρ k

variable [Nontrivial I]

theorem Choices.fixed_of_finite (S : Choices B d) (i : I)
    (norm : B.NormTheorem) (dense : DenseRange δ)
    (fin : Finite (Ab (p δ (S.level i)).ker)) : S.fixedAtOdd i := by
  obtain ⟨onto,op,_⟩ := properties δ (S.level i) (S.compact_level i) dense
  have triv := finite_ab_action _ onto op
    (fun f cl => (FiniteIsometries.no_finite_images B d norm).trivial f cl) fin
  intro w N _ cl _ fixed a x
  have le : commutator (p δ (S.level i)).ker ≤ N := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro y _ z _
    exact fixed y.val (by rw [MonoidHom.mem_ker.mp y.property]; exact Subgroup.one_mem _) z
  exact Subgroup.topologicalClosure_minimal _ le cl (triv a x)

theorem Choices.fixed_of_finite_away (S : Choices B d) (i : I)
    (norm : B.NormTheorem) (dense : DenseRange δ)
    (fin : ∀ w : OddPlace F, FiniteAbAway δ w.val) : S.fixedAtOdd i := by
  intro w
  have := FiniteIsometries.perfect_at B d norm w.val
  exact ((fin w).abelian dense (FiniteIsometries.no_finite_images B d norm)).centrality
    _ (S.compact_level i) dense (FiniteIsometries.dense_commutator B d norm)

theorem result_of_fixed (α : R ≃* (B.hermitian d).group)
    (norm : B.NormTheorem) (dense : DenseRange δ)
    (h : S.fixedAtOdd i → Conclusion S i ((δ).comp α.toMonoidHom) k) :
    HamiltonResult S i ((δ).comp α.toMonoidHom) k := by
  let ρ := (δ).comp α.toMonoidHom
  let U := S.level i
  have cp := S.compact_level i
  refine ⟨fun W cw => infinite_at_levels ρ U W cp cw (change_dense δ α dense) ?_,h⟩
  constructor
  intro fin
  let j := (change_kernel δ U cp α).some
  let e := (abEquiv (kernelEquiv δ U cp)).symm.trans (abEquiv j).symm
  have f : Finite (Ab (p δ U).ker) := Finite.of_injective e e.injective
  obtain ⟨_,_,inf⟩ := h (S.fixed_of_finite i norm dense f)
  exact (inf U cp).1.not_finite fin

end HamiltonSplit
end
end ACSP.Arithmetic
