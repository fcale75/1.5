import ACSP.HurwitzAdelicRanks

/-! # Change of local field and additive character in the trace pairing -/
namespace ACSP.Hurwitz.RankTransfer
open Sp Matrix Frequency Shear
noncomputable section
variable {F P k V : Type} [Field F] [Field P] [Field k] [AddCommGroup V] [Module k V]
    {ψ : F → kˣ} {φ : P → kˣ}
    {α : GroupSp (Fin 3) F →* V ≃ₗ[k] V}
    {β : GroupSp (Fin 3) P →* V ≃ₗ[k] V}
    (e : F ≃+* P)

theorem rank_map (M : Mat F) : (M.map e).rank = M.rank := by
  let _ : Algebra F P := e.toRingHom.toAlgebra
  exact Extension.rank_extension P M

theorem cross_trace (M : Mat F) (B : Mat P) :
    e.symm (trace (M.map e * B)) = trace (M * B.map e.symm) := by
  have h : (M.map e).map e.symm = M := by ext; simp
  rw [AddMonoidHom.map_trace,Matrix.map_mul,h]

variable [TopologicalSpace F] [TopologicalSpace P] [IsTopologicalRing F] [IsTopologicalRing P]

theorem character_scalar (D : CharacterData ψ) (T : CharacterData φ)
    (ct : Continuous e.symm) (s : F) (ns : s ≠ 0) :
    ∃ a : P, a ≠ 0 ∧ ∀ z : P, ψ (s * e.symm z) = φ (a*z) := by
  have := T.compact
  obtain ⟨a,h⟩ := Duality.represent T.O φ (fun z => ψ (s * e.symm z)) T.lc T.add
    (D.lc.comp_continuous (continuous_const.mul ct))
    (fun x y => by rw [map_add,mul_add,D.add]) T.conductor T.nz T.lim
  refine ⟨a,?_,h⟩
  rintro rfl
  obtain ⟨z,hz⟩ := D.nt
  have eq := h (e (s⁻¹*z))
  rw [RingEquiv.symm_apply_apply,mul_inv_cancel_left₀ ns,zero_mul,Duality.zero T.add] at eq
  exact hz eq

end
end ACSP.Hurwitz.RankTransfer
