import ACSP.HurwitzIntegralOperators
import ACSP.SpGeneration

/-! # Lifting the symplectic conjugator and the scalar multiplier -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3
open Sp Sp.Parameter
local notation "Sₚ" => GroupSp (Fin 3) ℚ_[p]
local notation "S₀" => GroupSp (Fin 3) (ZMod p)

def representative (a : ZMod p) : ℤ_[p] := a.val

theorem representative_reduce (a : ZMod p) : PadicInt.toZMod (representative a) = a := by
  rw [representative,map_natCast,ZMod.natCast_zmod_val]

theorem multiplier_lift (c : (ZMod p)ˣ) : ∃ u : ℤ_[p]ˣ, PadicInt.toZMod u.val = c.val := by
  have h : IsUnit (representative c.val) := by
    by_contra n
    have bad : representative c.val ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod]
      exact n
    exact c.ne_zero ((representative_reduce c.val).symm.trans (RingHom.mem_ker.mp bad))
  exact ⟨h.unit,representative_reduce _⟩

theorem symplectic_lift (p : ℕ) [Fact p.Prime] : Function.Surjective (reduce p) := by
  apply MonoidHom.range_eq_top.mp
  apply generate_shears
  · intro B h
    refine ⟨shear (B.map representative) (h.map _),?_⟩
    rw [reduce,map_shear]
    apply Subtype.ext
    have e : (B.map representative).map PadicInt.toZMod = B := by
      ext i j
      exact representative_reduce _
    exact congrArg (fun T => fromBlocks 1 T 0 1) e
  intro B h
  let A := B.map representative
  have ha : A.IsSymm := h.map _
  let g : CompactSp p := ⟨fromBlocks 1 0 A 1,by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [ha.eq]⟩
  refine ⟨g,Subtype.ext ?_⟩
  change (fromBlocks 1 0 A 1).map PadicInt.toZMod = fromBlocks 1 0 B 1
  have e : A.map PadicInt.toZMod = B := by
    ext i j
    exact representative_reduce _
  rw [fromBlocks_map,e]
  simp

end
end ACSP.Hurwitz.Integral
