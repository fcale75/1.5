import ACSP.ThetaReversePhase
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Two independent copies of a lattice model. -/
namespace ACSP.Theta
open Module
noncomputable section
variable {M k Y : Type} [AddCommGroup M] [Field k] [AddCommGroup Y] [Module k Y]
    {W : M → Y ≃ₗ[k] Y} {a : M → M → kˣ} {L : Set M} {φ : Y}
open scoped TensorProduct

def twoPhase (a : M → M → kˣ) (x y : M × M) : kˣ := a x.1 y.1 * a x.2 y.2

def twoOp (W : M → Y ≃ₗ[k] Y) (x : M × M) : Y ⊗[k] Y ≃ₗ[k] Y ⊗[k] Y :=
  TensorProduct.congr (W x.1) (W x.2)

theorem Law.two (w : Law a W) : Law (twoPhase a) (twoOp W) where
  zero f := by
    induction f using TensorProduct.inductionOn with
    | tmul x y => simp only [twoOp,TensorProduct.congr_tmul,Prod.fst_zero,Prod.snd_zero,w.zero]
    | add x y hx hy => rw [map_add,hx,hy]
  mul m n f := by
    induction f using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [twoOp,TensorProduct.congr_tmul,w.mul,TensorProduct.smul_tmul',
        TensorProduct.tmul_smul,smul_smul,twoPhase,Units.val_mul,Prod.fst_add,Prod.snd_add]
      rw [mul_comm]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]

omit [AddCommGroup M] in
theorem Fixed.two (h : Fixed L W φ) :
    Fixed (L ×ˢ L) (twoOp W) (φ ⊗ₜ[k] φ) := by
  intro x hx
  rw [twoOp,TensorProduct.congr_tmul,h _ hx.1,h _ hx.2]

omit [AddCommGroup M] in
theorem Cyclic.two (cy : Cyclic W φ) : Cyclic (twoOp W) (φ ⊗ₜ[k] φ) := by
  apply top_unique
  unfold Cyclic at cy
  rw [← TensorProduct.map₂_mk_top_top_eq_top k Y Y, ← cy, Submodule.map₂_span_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨m,rfl⟩,_,⟨n,rfl⟩,rfl⟩
  exact ⟨(m,n),rfl⟩

theorem two_nonzero (w : Law a W) (sep : Separates a L)
    (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ) : φ ⊗ₜ[k] φ ≠ 0 := by
  obtain ⟨f,hf,_⟩ := fixed_dual w sep h nz cy
  intro e
  have p := congrArg (TensorProduct.lift (f.smulRight f)) e
  simp [hf] at p

theorem Separates.two (sep : Separates a L) (zero : (0 : M) ∈ L)
    (left : ∀ x, a 0 x = 1) (right : ∀ x, a x 0 = 1) :
    Separates (twoPhase a) (L ×ˢ L) := by
  intro m n eq
  constructor
  · apply sep m.1 n.1
    ext l
    simpa [weight,twoPhase,left,right] using congrFun eq ⟨(l.val,0),l.property,zero⟩
  · apply sep m.2 n.2
    ext l
    simpa [weight,twoPhase,left,right] using congrFun eq ⟨(0,l.val),zero,l.property⟩

end
end ACSP.Theta
