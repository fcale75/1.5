import ACSP.HurwitzTransferFrequency

/-! # A conjugation in the adelic group suffices for the rank comparison -/
namespace ACSP.Hurwitz.RankTransfer
open Sp Matrix Frequency Shear
noncomputable section
variable {F P k V : Type} [Field F] [Field P] [Field k] [AddCommGroup V] [Module k V]
    {ψ : F → kˣ} {φ : P → kˣ}
    {α : GroupSp (Fin 3) F →* V ≃ₗ[k] V}
    {β : GroupSp (Fin 3) P →* V ≃ₗ[k] V}
    (e : F ≃+* P)

variable {G : Type} [Group G]
    (i : GroupSp (Fin 3) F →* G) (j : GroupSp (Fin 3) P →* G)

def Compatible : Prop :=
  ∃ (g : G) (s : F), s ≠ 0 ∧ ∀ (B : Mat P) (h : B.IsSymm),
    j (upper B h) * g = g * i (upper (s • B.map e.symm) ((h.map _).smul _))

variable [TopologicalSpace F] [TopologicalSpace P] [IsTopologicalRing F] [IsTopologicalRing P]
    (D : CharacterData ψ) (T : CharacterData φ) (ρ : G →* V ≃ₗ[k] V)

theorem rank_at_factor (ct : Continuous e.symm) (charts : Compatible e i j)
    (low : ∀ x M, M.IsSymm → freq T.add (ρ.comp j) M x → M.rank ≤ 1) :
    ∀ x M, M.IsSymm → freq D.add (ρ.comp i) M x → M.rank ≤ 1 := by
  obtain ⟨g,s,ns,h⟩ := charts
  apply transport_rank e D T (ρ g) s ct ns _ low
  intro B sym x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← LinearEquiv.mul_apply,
    ← _root_.map_mul,h B sym,_root_.map_mul,LinearEquiv.mul_apply]

end
end ACSP.Hurwitz.RankTransfer
