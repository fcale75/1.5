import ACSP.DihedralFrameComplement

/-! # The Gram matrix exchanges the two null vectors and fixes all other coordinates -/
namespace ACSP.Hermitian.Form.UnitPair
open Module Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {P : H.UnitPair} {z : V} {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m

def swap (m : ℕ) : Equiv.Perm (Fin 3 ⊕ Fin m) :=
  Equiv.swap (.inl 0) (.inl 2)

def frame (P : H.UnitPair) (z : V) (b : Fin m → V) : (J) → V :=
  Sum.elim ![P.e,P.first,z] b

theorem frame_gram (h : P.Partner z) (b : Fin m → V)
    (be : ∀ i, H.h (b i) P.e = 0) (bf : ∀ i, H.h (b i) P.first = 0)
    (bz : ∀ i, H.h (b i) z = 0)
    (bb : ∀ i j, H.h (b i) (b j) = if i = j then 1 else 0) (i j : J) :
    H.h (frame P z b i) (frame P z b j) = if i = swap m j then 1 else 0 := by
  have fe : H.h P.first P.e = 0 := by rw [H.symm,P.e_first,star_zero]
  have fz : H.h P.first z = 0 := by rw [H.symm,h.perp,star_zero]
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;>
      simp [frame,swap,Equiv.swap_apply_def,P.null,h.null,h.dual,reverse h.dual,
        P.left,P.e_first,fe,fz,h.perp]
  · rw [H.symm]
    fin_cases i <;> simp [frame,swap,Equiv.swap_apply_def,be,bf,bz]
  · fin_cases j <;> simp [frame,swap,Equiv.swap_apply_def,be,bf,bz]
  simp [frame,swap,Equiv.swap_apply_def,bb]

end
end ACSP.Hermitian.Form.UnitPair
