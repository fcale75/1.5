import ACSP.OddTowerStabilizer

/-! # Restriction to three variables preserves the rank bound

A character occurring on the smaller shear group extends to one
occurring on the whole shear group. Its matrix is the principal
submatrix on the three distinguished coordinates.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency
open scoped Matrix
variable {J P k V : Type} [Fintype J] [DecidableEq J] [Field P] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ}
    {ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P}

def smallShears (h : OnShears ι) : N (Fin 3) P →* N (Fin 3 ⊕ J) P :=
  (ι.comp (N (Fin 3) P).subtype).codRestrict _ (by
    intro a
    obtain ⟨B,hB,rfl⟩ := param a
    exact ⟨_,_,h B hB⟩)

theorem small_trace (h : OnShears ι) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (M : Matrix (Fin 3 ⊕ J) (Fin 3 ⊕ J) P) :
    (traceChar add M).comp (smallShears h) = traceChar add M.toBlocks₁₁ := by
  apply MonoidHom.ext
  intro a
  obtain ⟨B,hB,rfl⟩ := param a
  have e : smallShears h (n B hB) = n (pad J B) (pad_symm J hB) := Subtype.ext (h B hB)
  rw [MonoidHom.comp_apply,e]
  exact congrArg ψ (trace_pad M B)

variable [TopologicalSpace P] {D : CharacterData ψ}
    {ρ : GroupSp (Fin 3 ⊕ J) P →* V ≃ₗ[k] V}

theorem small_rank [IsAlgClosed k] (h : OnShears ι) (ct : Continuous ι)
    (R : Spectrum D ρ) : SmallRank D (ρ.comp ι) := by
  let μ := ρ.comp (N (Fin 3 ⊕ J) P).subtype
  refine ⟨fun x => (R.smooth x).comp_continuous ct,?_,?_⟩
  · intro a x
    obtain ⟨n,nz,e⟩ := R.per (smallShears h a) x
    rw [← map_pow] at e
    exact ⟨n,nz,e⟩
  intro χ x occ
  obtain ⟨ξ,same,det⟩ := Frequency.extend μ (fun a b => (commute a b).map μ)
    R.per (smallShears h) χ x occ
  obtain ⟨M,sym,rank,rfl⟩ := R.low _ _ det
  refine ⟨M.toBlocks₁₁,sym.submatrix Sum.inl,?_,same.symm.trans (small_trace h D.add M)⟩
  exact (M.rank_submatrix_le Sum.inl Sum.inl).trans rank

end ACSP.Sp.PlaneTest
