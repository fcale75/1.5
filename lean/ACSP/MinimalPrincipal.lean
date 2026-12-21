import ACSP.SquareEigenline
import ACSP.DivisionConjugation
import ACSP.PrincipalMap

/-! # A principal element of norm one closest to the identity acting nontrivially -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]
open scoped commutatorElement
open Filter Topology
variable [StarRing D] {K : Type} [Field K] [Algebra K D] (B : QuaternionModel K D)
    {G : Type} [Group G] (π : Dˣ →* G)

omit [IsUltrametricDist D] [StarRing D] [Algebra K D] in
theorem bracket_bound_aux (a b : Dˣ) :
    ((⁅a,b⁆ : Dˣ).val - 1) * (b.val*a.val) =
      (a.val-1)*(b.val-1) - (b.val-1)*(a.val-1) := by
  rw [sub_mul,one_mul,← Units.val_mul,← Units.val_mul,
    show (⁅a,b⁆ : Dˣ)*(b*a) = a*b by rw [commutatorElement_def]; group,
    Units.val_mul,Units.val_mul,sub_mul,sub_mul,one_mul,one_mul,mul_sub,mul_sub,mul_one,mul_one]
  abel

omit [StarRing D] [Algebra K D] in
theorem bracket_bound {a b : Dˣ} (ha : a ∈ principalUnits D) (hb : b ∈ principalUnits D)
    (ne : a ≠ 1) :
    ‖(⁅a,b⁆ : Dˣ).val-1‖ < ‖a.val-1‖ := by
  have pos : 0 < ‖a.val-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ne (Units.ext e))
  have e := congrArg norm (bracket_bound_aux a b)
  rw [norm_mul,norm_mul,small_unit ha,small_unit hb,mul_one,mul_one,sub_eq_add_neg
    ((a.val-1)*(b.val-1))] at e
  apply e.trans_lt
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_neg,norm_mul,norm_mul,mul_comm ‖b.val-1‖,max_self]
  exact mul_lt_of_lt_one_right pos hb

omit [IsUltrametricDist D] in
theorem norm_one_eq {d : Dˣ} (h : B.normUnits d = 1) : d.val * star d.val = 1 := by
  rw [← B.nrd_scalar,show B.nrd d.val = 1 from congrArg Units.val h,map_one]

theorem minimal_principal [NormedStarGroup D] [ProperSpace D] (op : IsOpen (π.ker : Set Dˣ))
    {d : Dˣ} (one : B.normUnits d = 1) (hd : d ∈ principalUnits D) (bad : π d ≠ 1) :
    ∃ a : Dˣ, B.normUnits a = 1 ∧ a ∈ principalUnits D ∧ π a ≠ 1 ∧
      ∀ b : Dˣ, B.normUnits b = 1 → ‖b.val-1‖ < ‖a.val-1‖ → π b = 1 := by
  have := compact_unitary (A := D)
  have ct : Continuous (Unitary.toUnits : unitary D → Dˣ) :=
    Units.isEmbedding_val₀.isInducing.continuous_iff.mpr continuous_subtype_val
  have c := (op.preimage ct).isClosed_compl.isCompact
  have norm := norm_one_eq B one
  let u : unitary D := ⟨d.val,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp norm,norm⟩⟩
  have eq : Unitary.toUnits u = d := Units.ext rfl
  have hu : Unitary.toUnits u ∉ π.ker := by rw [eq]; exact bad
  have cont : Continuous (fun x : unitary D => ‖x.val-1‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  obtain ⟨a,ha,min⟩ := c.exists_isMinOn ⟨u,hu⟩ cont.continuousOn
  have le : ‖a.val-1‖ ≤ ‖d.val-1‖ := min (a := u) hu
  refine ⟨Unitary.toUnits a,LocalGroups.Points.unitary_norm a,lt_of_le_of_lt le hd,ha,?_⟩
  intro b hb lt
  by_contra ne
  have h := norm_one_eq B hb
  let y : unitary D := ⟨b.val,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h,h⟩⟩
  have ey : Unitary.toUnits y = b := Units.ext rfl
  have out : Unitary.toUnits y ∉ π.ker := by rw [ey]; exact ne
  exact lt.not_ge (min (a := y) out)

end
end ACSP.OddDivision
