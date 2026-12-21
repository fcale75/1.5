import ACSP.NormalSubgroups
import ACSP.AxisCenter
import ACSP.OddForm

/-!
# Applying the normal subgroup theorem to a quaternionic group

In dimension at least two, change the sign of one coordinate.
The reflection in a line meeting both coordinate directions does
not commute with this element.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section

variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero D] [Fintype I] [DecidableEq I] [Nontrivial I]
    (B : QuaternionModel F D) (d : I → Fˣ)

theorem noncentral_element :
    ∃ x : (B.hermitian d).group, x ∉ Subgroup.center (B.hermitian d).group := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  let u : unitary D := ⟨-1,by simp [unitary]⟩
  have nu : u ≠ 1 := by
    intro h
    have e : (-1 : D) = 1 := congrArg Subtype.val h
    norm_num at e
  exact ⟨B.axis d i u,B.axis_noncentral d ne nu⟩

theorem isometry_normal (normal : CentralOrFull (B.hermitian d).group) :
    Group.IsPerfect (B.hermitian d).group ∧
    IsSimpleGroup ((B.hermitian d).group ⧸ Subgroup.center (B.hermitian d).group) := by
  obtain ⟨_,nc⟩ := B.noncentral_element d
  exact ⟨normal.perfect nc,normal.simple nc⟩

variable {B} {V : Type} [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F} {m : ℕ} [CharZero F]

theorem Signature.perfect (sig : Signature H σ e a) (norm : B.NormTheorem)
    (dim : 3 + m = finrank D V) (normal : CentralOrFull H.group) :
    Group.IsPerfect H.group := by
  let α := sig.coordinates norm dim
  obtain ⟨x,nc⟩ := B.noncentral_element (sig.diagonal m)
  apply normal.perfect (a := α x)
  intro c
  apply nc
  refine Subgroup.mem_center_iff.mpr fun y => α.injective ?_
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp c _

end
end ACSP.Hermitian.QuaternionModel
