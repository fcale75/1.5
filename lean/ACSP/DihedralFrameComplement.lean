import ACSP.DihedralNullComplement

/-! # Orthonormal vectors perpendicular to the three distinguished vectors -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
namespace UnitPair
variable (P : H.UnitPair)
open Isotropic QuaternionModel
variable {F : Type} [Field F] [CharZero F] [Algebra F D]
    {σ : F →+* ℝ} {u : V} {a : F} (sig : Signature H σ u a)
    {z : V}
open Module
variable {P} [FiniteDimensional D V]
    (B : QuaternionModel F D) (sur : B.NormTheorem) (h : P.Partner z)

include sig sur h in
theorem Partner.complement (m : ℕ) (dim : 3 + m ≤ finrank D V) :
    ∃ b : Fin m → V, (∀ i, H.h (b i) P.e = 0) ∧ (∀ i, H.h (b i) P.first = 0) ∧
      (∀ i, H.h (b i) z = 0) ∧ ∀ i j, H.h (b i) (b j) = if i = j then 1 else 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨b,be,bf,bz,bb⟩ := ih (by omega)
    let l : Fin (m+2) → V := Fin.cons P.first (Fin.cons z b)
    obtain ⟨x,nx,xe,xl⟩ := H.extra_vector P.e l (by omega)
    have xf : H.h x P.first = 0 := xl 0
    have xz : H.h x z = 0 := xl (Fin.succ 0)
    have xb (i : Fin m) : H.h x (b i) = 0 := xl i.succ.succ
    obtain ⟨t,ht⟩ := h.rescale sig B sur nx xe xz
    refine ⟨Fin.cons (t • x) b,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases <;> simp [H.mul,xe,be]
    · intro i
      cases i using Fin.cases <;> simp [H.mul,xf,bf]
    · intro i
      cases i using Fin.cases <;> simp [H.mul,xz,bz]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [H.mul_right,H.mul,ht]
    · rename_i j
      simp [H.mul,xb,(Fin.succ_ne_zero j).symm]
    · simp only [Fin.cons_zero,Fin.cons_succ]
      rw [H.symm,H.mul,xb,mul_zero,star_zero]
      simp
    · simp [bb]

end UnitPair

end
end ACSP.Hermitian.Form
