import ACSP.HurwitzTransferAction

/-! # Compatible upper shears identify the local factor -/
namespace ACSP.Hurwitz.RankTransfer
open Sp Matrix Frequency Shear Detection
noncomputable section
variable {F P G : Type} [Field F] [Field P] [Group G]
    (e : F ≃+* P)
    (i : Factor (GroupSp (Fin 3) F) G) (j : Factor (GroupSp (Fin 3) P) G)

theorem factor_le {U : Subgroup G} [U.Normal]
    (up : ∀ (B : Mat F) (h : B.IsSymm), i.incl (upper B h) ∈ U) :
    i.incl.range ≤ U := by
  have h : Subgroup.normalClosure (uppers (Fin 3) F) ≤ U.comap i.incl := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨B,hB,rfl⟩
    exact up B hB
  rw [normal_generation] at h
  rintro _ ⟨x,rfl⟩
  exact h (show x ∈ (⊤ : Subgroup (GroupSp (Fin 3) F)) from trivial)

theorem same_factor (charts : Compatible e i.incl j.incl) : i.incl.range = j.incl.range := by
  obtain ⟨g,s,ns,h⟩ := charts
  have ni := i.normal
  have nj := j.normal
  apply le_antisymm
  · apply factor_le i
    intro A sym
    let B := (s⁻¹ • A).map e
    have hb : B.IsSymm := (sym.smul _).map _
    have eq : s • B.map e.symm = A := by
      have m : B.map e.symm = s⁻¹ • A := by ext; simp [B]
      rw [m,smul_smul,mul_inv_cancel₀ ns,one_smul]
    have t := nj.conj_mem _ (show j.incl (upper B hb) ∈ j.incl.range from ⟨_,rfl⟩) g⁻¹
    rw [inv_inv,mul_assoc,h B hb,inv_mul_cancel_left] at t
    have v : upper (s • B.map e.symm) ((hb.map _).smul _) = upper A sym :=
      Subtype.ext (congrArg (fun a => fromBlocks 1 a 0 1) eq)
    rwa [v] at t
  apply factor_le j
  intro B hb
  have t := ni.conj_mem _ (show i.incl (upper (s • B.map e.symm) ((hb.map _).smul _)) ∈
    i.incl.range from ⟨_,rfl⟩) g
  rwa [← h B hb,mul_inv_cancel_right] at t

end
end ACSP.Hurwitz.RankTransfer
