import ACSP.WeilDeligneMatrices
import ACSP.WildTraces

/-! # Fixed vectors and covectors in dimension two

If two matrices fix the same nonzero vector and their commutator has
finite order, they commute. For a nonidentity A fixing the vector, the
adjugate of A−1 then supplies a common fixed covector. -/
namespace ACSP.LocalInertia
open Matrix Module
open scoped commutatorElement
noncomputable section
variable {k : Type} [Field k]
local notation "M" => Matrix (Fin 2) (Fin 2) k
local notation "G" => GL (Fin 2) k
variable {x : Fin 2 → k} {A B : GL (Fin 2) k}

theorem singular_of_fixed (nx : x ≠ 0) (ha : A.val *ᵥ x = x) :
    (A.val - 1).det = 0 :=
  exists_mulVec_eq_zero_iff.mp ⟨x,nx,by rw [sub_mulVec,ha,one_mulVec,sub_self]⟩

theorem comm_of_fixed [CharZero k] (nx : x ≠ 0)
    (ha : A.val *ᵥ x = x) (hb : B.val *ᵥ x = x)
    (tors : IsOfFinOrder ⁅A,B⁆) : Commute A B := by
  have inv {C : G} (h : C.val *ᵥ x = x) : (C⁻¹).val *ᵥ x = x := by
    calc
      _ = (C⁻¹).val *ᵥ C.val *ᵥ x := by rw [h]
      _ = x := by rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  have hc : ⁅A,B⁆.val *ᵥ x = x := by
    rw [commutatorElement_def,Units.val_mul,Units.val_mul,Units.val_mul,
      ← mulVec_mulVec,inv hb,← mulVec_mulVec,inv ha,← mulVec_mulVec,hb,ha]
  have det : ⁅A,B⁆.val.det = 1 := by
    change (GeneralLinearGroup.det ⁅A,B⁆).val = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  have eq (C : M) : (C-1).det = C.det - C.trace + 1 := by
    simp [det_fin_two,trace_fin_two]
    ring
  have tr := singular_of_fixed nx hc
  rw [eq,det] at tr
  obtain ⟨m,pos,hm⟩ := isOfFinOrder_iff_pow_eq_one.mp tors
  rw [← commutatorElement_eq_one_iff_commute]
  exact Units.ext (Hecke.Wild.finite_unipotent _ (by linear_combination -tr) det pos
    (by rw [← Units.val_pow_eq_pow_val,hm,Units.val_one]))

theorem common_adjugate (nx : x ≠ 0) (ha : A.val *ᵥ x = x) (hb : B.val *ᵥ x = x)
    (ne : A ≠ 1) (comm : Commute A B) :
    (A.val - 1).adjugate * B.val = (A.val - 1).adjugate := by
  let C := A.val - 1
  have ce : Commute C B.val := Commute.sub_left
    (show Commute A.val B.val from congrArg Units.val comm.eq) (Commute.one_left _)
  have formula (D : M) : D.adjugate = D.trace • (1 : M) - D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,trace_fin_two]
  have commute : Commute C.adjugate B.val := by
    rw [formula]
    exact ((Commute.one_left _).smul_left _).sub_left ce
  let V := LinearMap.ker C.mulVecLin
  have ht : V ≠ ⊤ := by
    intro e
    apply ne
    apply Units.ext
    apply sub_eq_zero.mp
    refine mulVec_injective (funext fun v => ?_)
    rw [zero_mulVec]
    exact show v ∈ V from e.symm ▸ Submodule.mem_top
  have lt := Submodule.finrank_lt ht
  rw [finrank_pi,Fintype.card_fin] at lt
  have mem : x ∈ V := by
    change C *ᵥ x = 0
    unfold C
    rw [sub_mulVec,one_mulVec,ha,sub_self]
  let y : V := ⟨x,mem⟩
  have ny : y ≠ 0 := fun h => nx (congrArg Subtype.val h)
  have nz : finrank k V ≠ 0 := by
    intro h
    have : x ∈ (⊥ : Submodule k (Fin 2 → k)) := (Submodule.finrank_eq_zero.mp h) ▸ mem
    exact nx this
  have dim : finrank k V = 1 := le_antisymm (Nat.le_of_lt_succ lt) (Nat.one_le_iff_ne_zero.mpr nz)
  have span := (finrank_eq_one_iff_of_nonzero y ny).mp dim
  change C.adjugate * B.val = C.adjugate
  rw [commute.eq]
  refine mulVec_injective (funext fun v => ?_)
  rw [← mulVec_mulVec]
  have hv : C.adjugate *ᵥ v ∈ V := by
    change C *ᵥ C.adjugate *ᵥ v = 0
    rw [mulVec_mulVec,mul_adjugate,show C.det = 0 from singular_of_fixed nx ha,
      zero_smul,zero_mulVec]
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp
    (show (⟨_,hv⟩ : V) ∈ Submodule.span k {y} by rw [span]; trivial)
  have e : a • x = C.adjugate *ᵥ v := congrArg Subtype.val eq
  rw [← e,mulVec_smul,hb]

end
end ACSP.LocalInertia
