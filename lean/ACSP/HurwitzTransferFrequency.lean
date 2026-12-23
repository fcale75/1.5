import ACSP.HurwitzTransferPairing

/-! # Frequency rank is preserved by a change of local coordinates

Only the intertwining of shears is needed. A scalar in their
parameters is allowed, as occurs for a change by a similitude.
-/
namespace ACSP.Hurwitz.RankTransfer
open Sp Matrix Frequency Shear
noncomputable section
variable {F P k V : Type} [Field F] [Field P] [Field k] [AddCommGroup V] [Module k V]
    {ψ : F → kˣ} {φ : P → kˣ}
    {α : GroupSp (Fin 3) F →* V ≃ₗ[k] V}
    {β : GroupSp (Fin 3) P →* V ≃ₗ[k] V}
    (e : F ≃+* P)

variable [TopologicalSpace F] [TopologicalSpace P]
    (D : CharacterData ψ) (T : CharacterData φ)
    (u : V ≃ₗ[k] V) (s : F)

def Shears (α : GroupSp (Fin 3) F →* V ≃ₗ[k] V)
    (β : GroupSp (Fin 3) P →* V ≃ₗ[k] V) : Prop :=
  ∀ (B : Mat P) (h : B.IsSymm) x,
    β (upper B h) (u x) = u (α (upper (s • B.map e.symm) ((h.map _).smul _)) x)

theorem change_frequency (compat : Shears e u s α β)
    {a : P} (h : ∀ z : P, ψ (s * e.symm z) = φ (a*z))
    {M : Mat F} {x : V} (occ : freq D.add α M x) :
    freq T.add β (a • M.map e) (u x) := by
  obtain ⟨f,hf,eq⟩ := (functional _ _ _).mp occ
  apply (functional _ _ _).mpr
  refine ⟨f.comp u.symm.toLinearMap,by simpa using hf,?_⟩
  intro b y
  obtain ⟨B,hB,rfl⟩ := Sp.param b
  obtain ⟨z,rfl⟩ := u.surjective y
  change f (u.symm (β (upper B hB) (u z))) =
    (φ (trace ((a • M.map e)*B)) : k) * f (u.symm (u z))
  rw [compat B hB,u.symm_apply_apply,u.symm_apply_apply,Matrix.smul_mul,
    trace_smul,smul_eq_mul,← h,cross_trace,← smul_eq_mul s,← trace_smul,← Matrix.mul_smul]
  exact eq (Sp.n _ ((hB.map e.symm).smul s)) z

variable [IsTopologicalRing F] [IsTopologicalRing P]

theorem transport_rank (ct : Continuous e.symm) (ns : s ≠ 0)
    (compat : Shears e u s α β)
    (low : ∀ x M, M.IsSymm → freq T.add β M x → M.rank ≤ 1) :
    ∀ x M, M.IsSymm → freq D.add α M x → M.rank ≤ 1 := by
  obtain ⟨a,ha,h⟩ := character_scalar e D T ct s ns
  intro x M sym occ
  have bound := low _ _ ((sym.map e).smul a) (change_frequency e D T u s compat h occ)
  rwa [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha),
    rank_map] at bound

end
end ACSP.Hurwitz.RankTransfer
